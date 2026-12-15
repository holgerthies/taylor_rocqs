(* The derivative of the solver's solution is p(y(t)).
   For the polynomial vector field f = shift_mpoly p y0, D = lie_deriv f
   (formalsolution.v) maps g to the derivative of g(y(t)), and
   tau_n(g) = (D^n g)(0) / n! are the Taylor coefficients of g along the solution.
   The solver's coefficients of component j are tau_n(x_j), and tau satisfies
   the Leibniz rule tau_n(g h) = sum_(k<=n) tau_k(g) tau_(n-k)(h).  Using
   seriesproduct.v, for every polynomial g the series sum_n tau_n(g) t^n converges
   to g(sol(t)).  Since tau_n(f_i) = (n+1) tau_(n+1)(x_i), the differentiated
   solution series of component i converges to f_i(sol(t)), so the differentiated vector
   series converges to f(sol(t)), and solution_derivative (odederivative.v) gives
   y'(t) = p(y(t)) on [-r, r]. *)
From Stdlib Require Import QArith Qminmax ZArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean realpowers tuple polynomial combinatorics polyivp.
Require Import maxnorm normedspace derivative odesolution polyderivative psderivative seriesproduct odederivative liederiv.
Require Import multiindex indexset hurwitz formalsolution polyhurwitz.

Section TaylorCoefficients.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Variables (d : nat) (f : (@mpoly R (S d))^(S d)).
Add Ring MRing : (ComSemiRingTheory (A := @mpoly R (S d))).
Local Notation D := (lie_deriv f).

(* the Taylor coefficients of g along the solution: the formal solution, divided by n! *)
Definition tau n g := ![n] * taylor_map D (eval_at 0) g n.

Lemma lie_deriv_const c : D (const_to_mpoly (S d) c) == 0.
Proof.
  unfold lie_deriv. apply sum_zero. intros.
  change (D[i] (const_to_mpoly (S d) c)) with (poly_pdiff i (const_to_mpoly (S d) c)).
  rewrite poly_pdiff_const. ring.
Qed.

Lemma tau_proper n g h : g == h -> tau n g == tau n h.
Proof.
  intros E. unfold tau. pose proof (hom_proper (f := taylor_map D (eval_at 0)) _ _ E) as P.
  specialize (P n). rewrite P. reflexivity.
Qed.

Lemma tau_plus n g h : tau n (g + h) == tau n g + tau n h.
Proof.
  unfold tau. pose proof (hom_add (f := taylor_map D (eval_at 0)) g h) as P.
  specialize (P n). rewrite P. simpl. ring.
Qed.

Lemma tau_const c n : tau n (const_to_mpoly (S d) c) == match n with O => c | S _ => 0 end.
Proof.
  unfold tau, taylor_map, eval_at. destruct n.
  - change (![0]) with (1 : R).
    change (Nat.iter 0 D (const_to_mpoly (S d) c)) with (const_to_mpoly (S d) c).
    rewrite const_to_mpoly_eval. ring.
  - rewrite Nat.iter_succ_r, lie_deriv_const, (iter_zero D), zero_poly_eval. ring.
Qed.

Lemma tau_deriv n g : ntimes (S n) (tau (S n) g) == tau n (D g).
Proof. unfold tau, taylor_map, eval_at. rewrite ntimes_invfact, Nat.iter_succ_r. reflexivity. Qed.

Lemma invfact_binomial n k : (k <= n)%nat -> ![n] * ntimes (binomial n k) 1 == ![k] * ![n - k].
Proof.
  intros Hk.
  assert (E : ntimes (binomial n k) 1 * factorial k * factorial (n - k) == (factorial n : R)).
  { rewrite <- ntimes_embed, !factorial_fact, <- !nat_mult_compat, binomial_fact by exact Hk; reflexivity. }
  pose proof (fact_invfact n) as Fn; pose proof (fact_invfact k) as Fk; pose proof (fact_invfact (n - k)) as Fnk.
  setoid_replace (![n] * ntimes (binomial n k) 1)
    with (![n] * (ntimes (binomial n k) 1 * factorial k * factorial (n - k)) * (![k] * ![n - k])).
  - rewrite E. setoid_replace (![n] * factorial n : R) with (1 : R) by (rewrite mulC; exact Fn). ring.
  - setoid_replace (![n] * (ntimes (binomial n k) 1 * factorial k * factorial (n - k)) * (![k] * ![n - k]))
      with (![n] * ntimes (binomial n k) 1 * (factorial k * ![k]) * (factorial (n - k) * ![n - k])) by ring.
    rewrite Fk, Fnk. ring.
Qed.

(* the Hurwitz product, divided by n!, is the Cauchy product of the coefficients divided by k! *)
Lemma hurwitz_mul_cprod (a b : H[nat, R]) n :
  ![n] * hurwitz_mul a b n == cprod (fun k => ![k] * a k) (fun k => ![k] * b k) n.
Proof.
  unfold hurwitz_mul, cprod; rewrite nat_splits_eq, nat_wsum, sum_mult.
  apply sum_ext; intros k Hk.
  rewrite ntimes_spec, ntimes_embed.
  setoid_replace (![n] * (ntimes (binomial n k) 1 * (a k * b (n - k)%nat)))
    with ((![n] * ntimes (binomial n k) 1) * (a k * b (n - k)%nat)) by ring.
  rewrite invfact_binomial by lia. ring.
Qed.

(* the Leibniz rule, from the formal solution *)
Lemma tau_mult n g h : tau n (g * h) == cprod (fun k => tau k g) (fun k => tau k h) n.
Proof.
  unfold tau. pose proof (hom_mul (f := taylor_map D (eval_at 0)) g h) as P.
  specialize (P n). rewrite P. apply hurwitz_mul_cprod.
Qed.
End TaylorCoefficients.

Section Solver.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing2: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.
Variables (d : nat) (p : (@mpoly R (S d))^(S d)) (y0 : R^(S d)).
(* the weight exponent of the coefficient bound *)
Variable kw : nat.
Add Ring MRing2 : (ComSemiRingTheory (A := @mpoly R (S d))).

(* the vector field used by the solver *)
Definition fs := shift_mpoly p y0.

(* the solver's coefficients of component j are the Taylor coefficients of x_j *)
Lemma coeff_tau j n : coeff d p y0 j n == tau d fs n (poly_comp1 j).
Proof.
  rewrite coeff_iter. reflexivity.
Qed.

Lemma lie_deriv_var j : (j < S d)%nat -> lie_deriv fs (poly_comp1 j) == tuple_nth j fs 0.
Proof.
  intros J. unfold lie_deriv. simpl pdiff. rewrite (sum_single _ j); auto.
  - rewrite pdiff_var1; auto. ring.
  - intros k K N. rewrite pdiff_var0; auto. ring.
Qed.

(* the differentiated series of component i has the Taylor coefficients of f_i *)
Lemma deriv_coeff i n : (i <= d)%nat -> ps_deriv (coeff d p y0 i) n == tau d fs n (tuple_nth i fs 0).
Proof.
  intros Hi. unfold ps_deriv. rewrite coeff_tau, tau_deriv. apply tau_proper. apply lie_deriv_var. lia.
Qed.

Lemma qhalf_qpow n : (qhalf n == qpow (Qmake 1 2) n)%Q.
Proof. induction n; simpl; [reflexivity|]. rewrite IHn. reflexivity. Qed.

Lemma cprod_pow (a b : nat -> R) x n :
  cprod (fun k => a k * npow x k) (fun k => b k * npow x k) n == cprod a b n * npow x n.
Proof.
  unfold cprod. rewrite (mulC (sum _ _)), sum_mult. apply sum_ext. intros k Hk.
  assert (E : npow x n == npow x k * npow x (n - k)).
  { rewrite <- npow_plus. replace (k + (n - k))%nat with n by lia. reflexivity. }
  rewrite E. ring.
Qed.

Lemma abs_npow x n : abs (npow x n) == npow (abs x) n.
Proof.
  induction n; simpl npow; [apply abs_pos, le_0_1|]. rewrite abs_mult, IHn. reflexivity.
Qed.

(* at a time t in [-r, r], every polynomial g has a geometric Taylor series
   sum_n tau_n(g) t^n with limit g(sol(t)) *)
Section AtTime.
Variable t : R.
Hypothesis It : in_interval (- rad d p y0 kw) (rad d p y0 kw) t.

Definition Sol : R^(S d) := sol d p y0 kw t.

Definition Pg (g : @mpoly R (S d)) := exists K q, geo_series (fun n => tau d fs n g * npow t n) K q g.[Sol].

Lemma Pg_proper g h : g == h -> Pg g -> Pg h.
Proof.
  intros E [K [q G]]. exists K, q. refine (geo_ext _ _ _ _ _ _ _ _ G).
  - intros n. rewrite (tau_proper d fs n g h E). reflexivity.
  - rewrite E. reflexivity.
Qed.

Lemma Pg_const c : Pg (const_to_mpoly (S d) c).
Proof.
  assert (G : forall (u : R) n, (match n with O => u | S _ => 0 end) * npow t n == match n with O => u | S _ => 0 end)
    by (intros u [|k]; simpl; ring).
  exists (abs c), (Qmake 1 2).
  refine (geo_ext _ _ _ _ _ _ _ _ (geo_const c (Qmake 1 2) ltac:(lra) ltac:(lra))).
  - intros n. rewrite tau_const. symmetry. apply G.
  - rewrite const_to_mpoly_eval. reflexivity.
Qed.

Lemma Pg_add g h : Pg g -> Pg h -> Pg (g + h).
Proof.
  intros [K1 [q1 G1]] [K2 [q2 G2]].
  pose proof G1 as [A0 [A1 _]]. pose proof G2 as [B0 [B1 _]].
  assert (M1 : (Qmax q1 q2 < 1)%Q) by (apply Q.max_lub_lt; auto).
  exists (K1 + K2), (Qmax q1 q2).
  refine (geo_ext _ _ _ _ _ _ _ _ (geo_add _ _ _ _ _ _ _
            (geo_weaken _ _ _ _ _ (Q.le_max_l q1 q2) M1 G1) (geo_weaken _ _ _ _ _ (Q.le_max_r q1 q2) M1 G2))).
  - intros n. cbv beta. rewrite tau_plus. ring.
  - rewrite mpoly_add_spec. reflexivity.
Qed.

Lemma Pg_mul g h : Pg g -> Pg h -> Pg (g * h).
Proof.
  intros [K1 [q1 G1]] [K2 [q2 G2]].
  pose proof G1 as [A0 [A1 _]]. pose proof G2 as [B0 [B1 _]].
  assert (M1 : (Qmax q1 q2 < 1)%Q) by (apply Q.max_lub_lt; auto).
  eexists. eexists.
  refine (geo_ext _ _ _ _ _ _ _ _ (geo_mul _ _ _ _ _ _ _
            (geo_weaken _ _ _ _ _ (Q.le_max_l q1 q2) M1 G1) (geo_weaken _ _ _ _ _ (Q.le_max_r q1 q2) M1 G2))).
  - intros n. rewrite cprod_pow, tau_mult. reflexivity.
  - rewrite mpoly_mul_spec. reflexivity.
Qed.

Lemma Pg_var j : (j <= d)%nat -> Pg (poly_comp1 j).
Proof.
  intros Hj. pose proof (abs_le_sym d p y0 kw t (proj1 It) (proj2 It)) as T1. pose proof (abs_nonneg t) as T0.
  exists (Kb kw), (Qmake 1 2).
  apply (geo_ext (fun n => coeff d p y0 j n * npow t n) _ _ _ ((sol d p y0 kw t) \_ j)).
  - intros n. rewrite coeff_tau. reflexivity.
  - rewrite poly_comp1_eval by lia. reflexivity.
  - apply (geo_of_limit); [lra|lra| | |].
    + apply (le_trans _ _ _ le_0_1), one_le_two_pow'.
    + intros n. rewrite abs_mult, abs_npow.
      apply (le_trans _ (Kb kw * npow (Rc d p y0 kw) n * npow (abs t) n)).
      { apply mul_le_le_compat_pos; [apply abs_nonneg|apply npow_pos; auto|apply coeff_bound; auto|apply le_refl]. }
      rewrite mulA, <- npow_mult. apply mul_le_compat_pos; [apply (le_trans _ _ _ le_0_1), one_le_two_pow'|].
      rewrite (iq_eq _ _ (Qeq_sym _ _ (qhalf_qpow n))), <- npow_inv2_qhalf.
      assert (R0 : 0 <= Rc d p y0 kw) by apply Rc_nonneg.
      apply npow_monotone; [apply mul_pos_pos; auto|].
      apply (le_trans _ (Rc d p y0 kw * rad d p y0 kw)); [apply mul_le_compat_pos; auto|].
      pose proof (mul_le_compat_pos inv2_pos (rad_Rc d p y0 kw)) as B.
      rewrite inv2_twice, mulC, mul1, mulC in B. rewrite mulC. exact B.
    + exact (sol_converges_nth d p y0 kw j t ltac:(lia) It).
Qed.

(* polynomials composed with polynomials satisfying Pg satisfy Pg *)
Lemma Pg_comp : forall m (h : @mpoly R m) (qs : @tuple m (@mpoly R (S d))),
  (forall k, (k < m)%nat -> Pg (tuple_nth k qs 0)) -> Pg (mpoly_composition h qs).
Proof.
  induction m; intros h qs Hq.
  - apply (Pg_proper (const_to_mpoly (S d) h)); [reflexivity|apply Pg_const].
  - destruct (destruct_tuple_cons qs) as [q0 [qs' E]]. subst qs.
    assert (Ht : forall k, (k < m)%nat -> Pg (tuple_nth k qs' 0)).
    { intros k K. specialize (Hq (S k) ltac:(lia)). rewrite tuple_nth_cons_tl in Hq. exact Hq. }
    assert (H0q : Pg q0) by (specialize (Hq 0%nat ltac:(lia)); rewrite tuple_nth_cons_hd in Hq; exact Hq).
    induction h as [|h0 h IHh].
    + apply (Pg_proper (const_to_mpoly (S d) 0)); [|apply Pg_const].
      rewrite const_to_mpoly_zero. symmetry. apply composition_zero. reflexivity.
    + apply (Pg_proper _ _ (symmetry (mpoly_composition_cons h0 h q0 qs'))).
      apply Pg_add; [apply IHm; auto|]. apply Pg_mul; auto.
Qed.

Lemma Pg_f i : (i <= d)%nat -> Pg (tuple_nth i fs 0).
Proof.
  intros Hi. unfold fs, shift_mpoly. destruct seq_to_tuple as [x Hx].
  rewrite (tuple_map_nth _ _ _ _ 0) by lia. apply Pg_comp. intros k K.
  rewrite Hx by auto. apply Pg_add; [apply Pg_var; lia|apply Pg_const].
Qed.
End AtTime.

(* convergence in R^n with the maximum norm is componentwise convergence *)
Lemma common_index (P : nat -> nat -> Prop) n :
  (forall i N N', (N <= N')%nat -> P i N -> P i N') ->
  (forall i, (i < n)%nat -> exists N, P i N) -> exists N, forall i, (i < n)%nat -> P i N.
Proof.
  intros Mono. induction n as [|n IH]; intros H.
  - exists 0%nat. intros; lia.
  - destruct IH as [N HN]; [intros i Hi; apply H; lia|].
    destruct (H n ltac:(lia)) as [N' HN'].
    exists (Nat.max N N'). intros i Hi. destruct (PeanoNat.Nat.eq_dec i n) as [->|Ne].
    + apply (Mono _ N'); [lia|exact HN'].
    + apply (Mono _ N); [lia|apply HN; lia].
Qed.

Lemma vconverges_components {n} (u : nat -> R^n) (l : R^n) :
  (forall i, (i < n)%nat -> converges_to (fun N => (u N) \_ i) (l \_ i)) -> vconverges_to u l.
Proof.
  intros H eps He.
  destruct (common_index (fun i N0 => forall N, (N0 <= N)%nat -> abs (l \_ i - (u N) \_ i) <= inject_Q eps) n)
    as [N0 HN0].
  - intros i N N' Le P M HM. apply P. lia.
  - intros i Hi. apply (H i Hi eps He).
  - exists N0. intros N HN. apply max_norm_lub; [apply inject_Q_nonneg', Qlt_le_weak, He|].
    intros i Hi. rewrite vsub_nth by auto. apply HN0; auto.
Qed.

(* component i of the differentiated vector series is the differentiated series of coeff i *)
Lemma vps_deriv_nth i t N : (i <= d)%nat ->
  (vps_sum (vps_deriv (coeffs d p y0)) t N) \_ i == ps_sum (ps_deriv (coeff d p y0 i)) t N.
Proof.
  intros Hi. rewrite vps_sum_nth by lia. unfold ps_sum. apply sum_ext. intros m _.
  unfold vps_deriv, ps_deriv. change (vscale (ntimes (S m) 1) (coeffs d p y0 (S m)))
    with (scalar_mult (ntimes (S m) 1) (coeffs d p y0 (S m))).
  rewrite scalar_mult_spec, coeffs_nth by lia. rewrite !ntimes_spec. ring.
Qed.

(* the derivative of the solution is fs(sol(t)) on [-r, r] *)
Theorem solution_ode :
  is_derivative (fun t => vadd y0 (sol d p y0 kw t)) (fun t => poly_field fs (Sol t)) (- rad d p y0 kw) (rad d p y0 kw).
Proof.
  apply (solution_derivative d p y0 kw). intros t It.
  apply vconverges_components. intros i Hi.
  destruct (Pg_f t It i ltac:(lia)) as [K [q G]].
  intros eps He. destruct (geo_converges _ _ _ _ G eps He) as [N0 HN]. exists N0. intros N HN'.
  rewrite poly_field_nth, vps_deriv_nth by lia.
  unfold ps_sum. rewrite (sum_ext _ (fun n => tau d fs n (tuple_nth i fs 0) * npow t n)).
  - apply HN; auto.
  - intros n _. rewrite deriv_coeff by lia. reflexivity.
Qed.

(* the same statement with the original field: y'(t) = p(y(t)) where y(t) = y0 + sol(t) *)
Definition Ysol t : R^(S d) := vadd y0 (sol d p y0 kw t).

Lemma Ysol_nth t k : (k < S d)%nat -> (Ysol t) \_ k == y0 \_ k + (sol d p y0 kw t) \_ k.
Proof. intros Hk. unfold Ysol. change (vadd y0 (sol d p y0 kw t)) with (y0 + sol d p y0 kw t). apply vec_plus_spec, Hk. Qed.

Lemma eval_tuple_rec_nth {n m} (qs : @tuple n (@mpoly R m)) xs k : (k < n)%nat ->
  tuple_nth k (eval_tuple_rec qs xs) 0 == (tuple_nth k qs 0).[xs].
Proof.
  revert k. induction n; intros k K; [lia|].
  destruct (destruct_tuple_cons qs) as [q0 [qs' ->]]. rewrite eval_tuple_rec_cons.
  destruct k.
  - rewrite !tuple_nth_cons_hd. reflexivity.
  - rewrite !tuple_nth_cons_tl. apply IHn. lia.
Qed.

Lemma fs_eval i t : (i <= d)%nat -> (tuple_nth i fs 0).[Sol t] == (tuple_nth i p 0).[Ysol t].
Proof.
  intros Hi. unfold fs, shift_mpoly. destruct seq_to_tuple as [x Hx].
  rewrite (tuple_map_nth _ _ _ _ 0) by lia. rewrite mpoly_composition_spec.
  apply (pmeval_proper2 _ _ _ (reflexivity _)). apply (tuple_nth_ext' _ _ 0 0). intros k K.
  rewrite eval_tuple_rec_nth, Hx by auto. rewrite mpoly_add_spec, poly_comp1_eval, const_to_mpoly_eval.
  rewrite Ysol_nth by auto. unfold Sol. ring.
Qed.

Theorem solution_is_ode : ode_solution (poly_field p) (- rad d p y0 kw) (rad d p y0 kw) Ysol.
Proof.
  apply (is_derivative_ext _ (fun t => poly_field fs (Sol t))); [|exact solution_ode].
  intros t. apply (tuple_nth_ext' _ _ 0 0). intros i Hi. rewrite !poly_field_nth by auto. apply fs_eval. lia.
Qed.
End Solver.
