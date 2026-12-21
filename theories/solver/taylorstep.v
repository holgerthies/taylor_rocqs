(* The step of the solver from derivative polynomials computed once in advance.
   The Taylor sum of order N from the derivative polynomials P_n = L_p^n(x_i) of p, evaluated
   at y, is y_i plus the partial sum of the solution germ of p shifted to y (polystep.v).
   Over a complete normed algebra E with time in a normed algebra K acting on E, the Taylor
   polynomial evaluated by Horner's scheme with the action (taylor_value_with): taylor_error_on,
   its distance to the step value, and taylor_increment_on, its distance to y_i.  The solver's
   taylor_value is the instance K = E = R. *)
From Stdlib Require Import Psatz List Ring ZArith QArith.
From Stdlib Require Import Setoid Classes.SetoidClass.
Import ListNotations.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean realpowers tuple polynomial combinatorics liederiv polyivp psderivative germeval qpower seriesproduct intervalproj polystep formalsolution.
Require Import normedspace normedalgebra taylorseries germ germops germode.
Open Scope algebra_scope.

(* shifting a polynomial system x |-> x + y0 commutes with Lie derivatives *)
Section Shift.
Context `{A_semiRing : SemiRing}.
Add Ring SRing: (ComSemiRingTheory (A := A)).

(* composition distributes over finite sums *)
Lemma mpoly_composition_sum {m n} (f : nat -> @mpoly A m) (g : (@mpoly A (S n))^m) i :
  mpoly_composition (sum f i) g == sum (fun j => mpoly_composition (f j) g) i.
Proof.
  induction i; [apply composition_zero; reflexivity|].
  rewrite !sum_S, poly_composition_plus_comp, IHi; reflexivity.
Qed.

Lemma sum_delta {d} (X : nat -> @mpoly A (S d)) (j m : nat) : (j < m)%nat -> (m <= S d)%nat ->
  sum (fun k => D[j] (poly_comp1 (m := S d) k) * X k) m == X j.
Proof.
  intros Hjm Hm.
  induction m; [lia|].
  rewrite sum_S.
  assert (Z : forall l, (l <= S d)%nat -> (forall k, (k < l)%nat -> j <> k) ->
                   sum (fun k => D[j] (poly_comp1 (m := S d) k) * X k) l == 0).
  { intros l Hl Hne. induction l; [reflexivity|].
    rewrite sum_S, poly_comp_diff0 by (apply Hne; lia).
    rewrite IHl by (try lia; intros; apply Hne; lia).
    rewrite mulC, mul0, add0. reflexivity. }
  destruct (PeanoNat.Nat.eq_dec j m).
  - subst. rewrite poly_comp_diff1 by lia.
    rewrite Z by (try lia; intros; lia).
    rewrite addC, add0, mulC, mul1. reflexivity.
  - rewrite IHm by lia. rewrite poly_comp_diff0 by auto.
    rewrite mulC, mul0, add0. reflexivity.
Qed.

(* derivatives commute with the shift x |-> x + y0 *)
Lemma pdiff_shift {d} (y0 : A^(S d)) (tau : (@mpoly A (S d))^(S d))
  (Htau : forall i, (i < S d)%nat -> tau\_i == poly_comp1 i + const_to_mpoly (S d) y0\_i)
  (g : @mpoly A (S d)) j : (j < S d)%nat -> D[j] (mpoly_composition g tau) == mpoly_composition (D[j] g) tau.
Proof.
  intros Hj.
  setoid_rewrite mpoly_pdiff_chain.
  transitivity (sum (fun k => D[j] (poly_comp1 (m := S d) k) * mpoly_composition (poly_pdiff k g) tau) (S d)).
  - apply sum_ext; intros k Hk.
    apply mult_poly_proper; [|reflexivity].
    rewrite Htau by lia.
    rewrite poly_pdiff_plus, poly_pdiff_const, add0. reflexivity.
  - rewrite (sum_delta (fun k => mpoly_composition (poly_pdiff k g) tau)) by lia. reflexivity.
Qed.

(* the derivative polynomials of the shifted system are the shifted derivative polynomials *)
Lemma iter_shift {d} (y0 : A^(S d)) (tau : (@mpoly A (S d))^(S d))
  (Htau : forall i, (i < S d)%nat -> tau\_i == poly_comp1 i + const_to_mpoly (S d) y0\_i)
  (f : (@mpoly A (S d))^(S d)) i n : (i < S d)%nat ->
  Nat.iter (S n) (lie_deriv (tuple_map (fun q => mpoly_composition q tau) f)) (poly_comp1 i)
  == mpoly_composition (Nat.iter (S n) (lie_deriv f) (poly_comp1 i)) tau.
Proof.
  intros Hi.
  set (f' := tuple_map (fun q => mpoly_composition q tau) f).
  assert (step : forall n, (forall j, (j < S d)%nat -> D[j] (Nat.iter n (lie_deriv f') (poly_comp1 i)) == mpoly_composition (D[j] (Nat.iter n (lie_deriv f) (poly_comp1 i))) tau) ->
                      Nat.iter (S n) (lie_deriv f') (poly_comp1 i) == mpoly_composition (Nat.iter (S n) (lie_deriv f) (poly_comp1 i)) tau).
  { intros m IH. simpl Nat.iter. unfold lie_deriv at 1 2.
    change (sum (fun j => f'\_j * D[j] (Nat.iter m (lie_deriv f') (poly_comp1 i))) (S d) == mpoly_composition (sum (fun j => f\_j * D[j] (Nat.iter m (lie_deriv f) (poly_comp1 i))) (S d)) tau).
    rewrite mpoly_composition_sum.
    apply sum_ext; intros j Hj.
    rewrite poly_composition_mult_comp, <-IH by lia.
    unfold f'. rewrite (tuple_map_nth _ _ _ _ 0) by lia. reflexivity. }
  induction n; apply step.
  - intros j Hj. simpl Nat.iter.
    rewrite <-pdiff_shift by eauto.
    rewrite poly_comp1_composition, Htau by lia.
    setoid_rewrite poly_pdiff_plus. rewrite poly_pdiff_const, add0. reflexivity.
  - intros j Hj. rewrite IHn. apply (pdiff_shift y0); auto.
Qed.
End Shift.

Section TaylorError.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Add Ring ERing : (ComSemiRingTheory (A := E)).

Variables (d : nat) (p : (@mpoly E (S d))^(S d)) (y : E^(S d)) (i : nat) (rho : Q).
Context `{rho_pos : !QPos rho}.
Hypothesis Hi : (i < S d)%nat.

(* the Hurwitz coefficients P_n(y) of the Taylor sum *)
Definition taylor_hcoeffs n : E := (Nat.iter n (lie_deriv p) (poly_comp1 i)).[y].

(* the coefficients: P_0(y) = y_i and P_(k+1)(y) is the coefficient of the shifted solution *)
Lemma taylor_hcoeffs_zero : taylor_hcoeffs 0 == y\_i.
Proof. unfold taylor_hcoeffs. cbn [Nat.iter]. apply poly_comp1_eval. Qed.

Lemma taylor_hcoeffs_shift k : taylor_hcoeffs (S k) == gcoeff d p y i (S k).
Proof.
  unfold gcoeff, fs, shift_mpoly. destruct (seq_to_tuple _ _) as [tau Htau].
  assert (Htau' : forall j, (j < S d)%nat -> tau\_j == poly_comp1 j + const_to_mpoly (S d) y\_j)
    by (intros; rewrite Htau; auto; reflexivity).
  assert (Ey : eval_tuple_rec tau 0 == y).
  { apply (tuple_nth_ext' _ _ 0 0); intros j Hj.
    rewrite eval_tuple_rec_nth, Htau' by auto.
    rewrite mpoly_add_spec, poly_comp1_eval, const_to_mpoly_eval, vec0_nth. ring. }
  unfold taylor_hcoeffs. rewrite (iter_shift y tau Htau' p i k Hi), mpoly_composition_spec, Ey. reflexivity.
Qed.

(* Time in a normed algebra K acting on E *)
Section Ball.
Context {Time : Type} `{Time_alg : NormedAlgebra (CR := CR) Time}.
Context `{T_act : !NormedModule (CR := CR) Time E} `{!AlgebraModule Time E}.

Local Abbreviation tsum t N := (vsum (tterm taylor_hcoeffs t) N).
Local Abbreviation ssum t N := (vsum (tterm (gcoeff d p y i) t) N).

(* the Taylor sum is y_i plus the partial sum of the shifted solution *)
Lemma taylor_shift (t : Time) n : tsum t (S n) == vadd (y\_i) (ssum t (S n)).
Proof.
  rewrite !vsum_S_fun. unfold tterm at 1 3. cbn [act_pow]. change (![0]) with (1 : R). rewrite !vscale1.
  rewrite taylor_hcoeffs_zero, (gcoeff_zero d p y i Hi), (alg_zero (E := E)), vadd0_l.
  apply vadd_proper; [reflexivity|]. apply vsum_ext. intros k _. unfold tterm.
  apply vscale_proper; [reflexivity|]. apply act_pow_setoid, taylor_hcoeffs_shift.
Qed.

(* the Taylor polynomial of order n with coefficients sc k (P_k(y)), sc k c = c / k!, evaluated
   at t by Horner's scheme with the action of t, is the Taylor sum *)
Lemma eval_poly_act_vsum (q : @poly E) (x : Time) :
  eval_poly_act act q x == vsum (fun n => act_pow x n (nth n q 0)) (length q).
Proof.
  induction q as [|h q IH]; cbn [eval_poly_act length].
  - apply alg_zero.
  - rewrite vsum_S_fun, alg_add, IH, act_vsum_r. reflexivity.
Qed.

Lemma taylor_value_with_terms (sc : nat -> E -> E) (Hsc : forall k c, sc k c == vscale ![k] c) (t : Time) n :
  taylor_value_with act sc (taylor_list (poly_lie_deriv p) (poly_comp1 i) n) y t == tsum t (S n).
Proof.
  unfold taylor_value_with. rewrite eval_poly_act_vsum, taylor_coeffs_with_length, taylor_list_length.
  apply vsum_ext. intros k Hk. unfold tterm.
  rewrite taylor_coeffs_with_nth by (rewrite taylor_list_length; exact Hk).
  rewrite Hsc, act_pow_vscale. apply vscale_proper; [reflexivity|]. apply act_pow_proper.
  rewrite rev_nth by (rewrite taylor_list_length; exact Hk). rewrite taylor_list_length.
  replace (S n - S k)%nat with (n - k)%nat by lia.
  rewrite taylor_list_nth, poly_lie_deriv_eq by lia. reflexivity.
Qed.

Variable Y : Time -> E^(S d).
Hypothesis HY : forall t, `|t| <= inject_Q (tmax rho (qM d p y rho)) -> forall j (Hj : (j < S d)%nat) Hx,
  tuple_nth j (Y t) vzero == germ_eval (ygerm _ rho _ rho_pos (qM_pos d p y rho) (Fh_l1 d p y rho) j Hj) (time_point t) Hx.

(* the step value and the Taylor sum of order N differ by at most 2 rho q^(N+1)
   for q >= |t| Rb, 2 q <= 1 *)
Lemma taylor_error_on (sc : nat -> E -> E) (Hsc : forall k c, sc k c == vscale ![k] c) t (Ht : `|t| <= inject_Q (tmax rho (qM d p y rho))) N q :
  `|t| * Rb d p y rho <= q -> (1 + 1) * q <= 1 ->
  `|vsub (vadd (y\_i) (tuple_nth i (Y t) vzero)) (taylor_value_with act sc (taylor_list (poly_lie_deriv p) (poly_comp1 i) N) y t)|
    <= (1 + 1) * inject_Q rho * npow q (S N).
Proof.
  intros Hq Hq2. rewrite (taylor_value_with_terms sc Hsc), taylor_shift, vsub_vadd, vsub_diag, vadd0_l.
  apply (step_tail d p y rho Y HY); auto.
  - apply (le_trans _ (`|t| * Rb d p y rho)); [apply mul_pos_pos; [apply norm_nonneg|apply (le_trans _ _ _ (Rc_nonneg d p y rho) (Rc_le_Rb d p y rho))]|exact Hq].
  - apply (le_trans _ (`|t| * Rb d p y rho)); [|exact Hq]. apply mul_le_compat_pos; [apply norm_nonneg|apply Rc_le_Rb].
Qed.
(* the Taylor sum differs from y_i by at most 2 rho |t| Rb for 2 |t| Rb <= 1 *)
Lemma taylor_increment_on (sc : nat -> E -> E) (Hsc : forall k c, sc k c == vscale ![k] c) (t : Time) N : (1 + 1) * (`|t| * Rb d p y rho) <= 1 ->
  `|vsub (taylor_value_with act sc (taylor_list (poly_lie_deriv p) (poly_comp1 i) N) y t) (y\_i)|
    <= (1 + 1) * inject_Q rho * (`|t| * Rb d p y rho).
Proof.
  intros Hq. rewrite (taylor_value_with_terms sc Hsc), taylor_shift, vsub_vadd_l.
  set (q := `|t| * Rb d p y rho) in *. set (K := (inject_Q rho : R)).
  assert (q0 : 0 <= q) by (apply mul_pos_pos; [apply norm_nonneg|apply (le_trans _ _ _ (Rc_nonneg d p y rho) (Rc_le_Rb d p y rho))]).
  assert (K0 : 0 <= K) by apply (rho_nonneg rho).
  assert (Tm : forall m, `|tterm (gcoeff d p y i) t m| <= K * npow q m).
  { intros m. apply (le_trans _ _ _ (tterm_norm _ _ _)).
    apply (le_trans _ (npow (`|t|) m * (K * npow (Rc d p y rho) m))).
    { setoid_replace (npow (`|t|) m * ![m] * `|gcoeff d p y i m|) with (npow (`|t|) m * (![m] * `|gcoeff d p y i m|)) by ring.
      apply mul_le_compat_pos; [apply npow_pos, norm_nonneg|].
      pose proof (coeff_bound d p y rho i m Hi) as B. unfold coeff in B. rewrite norm_scale, (abs_pos (![m])) in B by apply invfact_pos.
      exact B. }
    setoid_replace (npow (`|t|) m * (K * npow (Rc d p y rho) m)) with (K * npow (`|t| * Rc d p y rho) m) by (rewrite npow_mult; ring).
    apply mul_le_compat_pos; [exact K0|].
    apply npow_monotone; [apply mul_pos_pos; [apply norm_nonneg|apply Rc_nonneg]|].
    apply mul_le_compat_pos; [apply norm_nonneg|apply Rc_le_Rb]. }
  assert (T0 : tterm (gcoeff d p y i) t 0 == vzero).
  { unfold tterm. cbn [act_pow]. rewrite (gcoeff_zero d p y i Hi), (alg_zero (E := E)). apply vscale_vzero. }
  (* |sum_(1 <= m <= n) c_m t^m| <= 2 K q - 2 K q^(n+1), since the term m = 0 vanishes *)
  assert (C : forall n, `|ssum t (S n)| <= (1 + 1) * K * q - (1 + 1) * K * npow q (S n)).
  { intros n. assert (S1 : ssum t 1 == vzero) by (rewrite vsum_S_fun, T0; cbn [vsum vsum_list seq]; apply vadd0).
    rewrite <- (vsub_vzero (ssum t (S n))), <- S1.
    pose proof (geometric_partial_diff _ K q 1 (S n) q0 Hq Tm ltac:(lia)) as G.
    cbn [npow] in G. rewrite mul1 in G. exact G. }
  apply (le_trans _ _ _ (C N)). apply le_iff_le0.
  setoid_replace ((1 + 1) * K * q - ((1 + 1) * K * q - (1 + 1) * K * npow q (S N))) with ((1 + 1) * K * npow q (S N)) by ring.
  apply mul_pos_pos; [apply mul_pos_pos; [|exact K0]|apply npow_pos, q0].
  rewrite <- Q1, <- archimedean.Qplus. apply inject_Q_nonneg. discriminate.
Qed.
End Ball.

End TaylorError.

Section TaylorValue.
Context `{CR : ConstructiveReals}.
Local Notation A := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRingV: (ComRingTheory (A := A)).

Variables (d : nat) (p : (@mpoly A (S d))^(S d)) (y : A^(S d)) (i : nat) (rho : Q).
Context `{rho_pos : !QPos rho}.
Hypothesis Hi : (i < S d)%nat.

Lemma inv_fact_scale k (c : A) : inv_fact k * c == vscale ![k] c.
Proof. rewrite inv_fact_inv_factorial. reflexivity. Qed.

(* over the reals: the solver's taylor_value at real time t *)
Lemma taylor_value_error t (Ht : abs t <= rad d p y rho) N q : abs t * Rb d p y rho <= q -> (1 + 1) * q <= 1 ->
  abs ((sol d p y rho t) \_ i + y\_i - taylor_value (taylor_list (poly_lie_deriv p) (poly_comp1 i) N) y t) <= (1 + 1) * inject_Q rho * npow q (S N).
Proof.
  intros Hq Hq2.
  pose proof (taylor_error_on d p y i rho Hi (Time := A) (sol d p y rho) (sol_ball d p y rho) _ inv_fact_scale t
    (le_trans _ _ _ Ht (rad_tmax d p y rho)) N q Hq Hq2) as T.
  change (abs (y\_i + (sol d p y rho t) \_ i - taylor_value (taylor_list (poly_lie_deriv p) (poly_comp1 i) N) y t) <= (1 + 1) * inject_Q rho * npow q (S N)) in T.
  setoid_replace ((sol d p y rho t) \_ i + y\_i) with (y\_i + (sol d p y rho t) \_ i) by ring. exact T.
Qed.

Lemma taylor_value_increment t N : (1 + 1) * (abs t * Rb d p y rho) <= 1 ->
  abs (taylor_value (taylor_list (poly_lie_deriv p) (poly_comp1 i) N) y t - y\_i) <= (1 + 1) * inject_Q rho * (abs t * Rb d p y rho).
Proof. exact (taylor_increment_on d p y i rho Hi (Time := A) _ inv_fact_scale t N). Qed.
End TaylorValue.
