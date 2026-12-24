(* Power series: termwise derivative, products, and the Taylor series of a formal solution. *)
From Stdlib Require Import QArith Qminmax ZArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean combinatorics powers multiindex hurwitz formalsolution normedspace derivative.

(* The derivative of a power series with coefficients in a normed module E over a normed
   algebra A (normedspace.v).
   Let K, z, rho >= 0 with 2 rho z <= 1, let |c_n| <= K z^n, and let s, s' be the
   limits of
     sum_n x^n c_n   and   sum_n (n+1) x^n c_(n+1)
   for every x in a domain D, where |x| <= rho.  Then s' is the derivative of s on
   D (is_derivative_on, derivative.v); for A = R and D = [a, b] this is is_derivative.  K, z and rho are elements of R, as in the ODE solver,
   whose radius and bounds are not rationals; for eps the rational delta is
     eps / (U + 1),   U = upper (8 K z^2).
   The proof bounds  y^n - x^n - n x^(n-1) (y - x)  by  E_n |y - x|^2  and shows
   sum_n K z^n E_n <= 8 K z^2.  To pass from partial sums to the limits we need
   that <= is closed (le_closed, archimedean.v). *)
(* rational facts for the modulus eps / (L + 1) and the split of the tolerance eta *)
Lemma mod_facts eps L : (0 < eps)%Q -> (0 <= L)%Q ->
  (0 < eps / (L + 1))%Q /\ (L * (eps / (L + 1)) <= eps)%Q.
Proof.
  intros. set (m := (eps / (L + 1))%Q).
  assert (E : Qeq (m * (L + 1)) eps) by (unfold m; field; intro; lra).
  assert (M : (0 < m)%Q) by (apply Qlt_shift_div_l; lra).
  split; [auto|nra].
Qed.

Lemma split_facts eta rho : (0 < eta)%Q -> (0 <= rho)%Q ->
  (0 < eta / 3)%Q /\ (0 < eta / (3 * (2 * rho + 1)))%Q /\
  (eta / 3 + (eta / 3 + eta / (3 * (2 * rho + 1)) * (2 * rho)) <= eta)%Q.
Proof.
  intros. set (t := (eta / (3 * (2 * rho + 1)))%Q).
  assert (E : Qeq (t * (3 * (2 * rho + 1))) eta) by (unfold t; field; intro; lra).
  assert (T : (0 < t)%Q) by (apply Qlt_shift_div_l; lra).
  split; [apply Qlt_shift_div_l; lra|]. split; [auto|].
  assert (E3 : Qeq (eta / 3 * 3) eta) by field. nra.
Qed.

Section PowerSeriesDerivative.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

(* a rational upper bound *)
Definition qupper (x : R) : Q := inject_Z (Z.of_nat (upper x)).

Lemma qupper_spec x : x <= inject_Q (qupper x).
Proof.
  apply (le_trans _ _ _ (upper_spec _)). rewrite ntimes_spec, mul1, embNatQ. apply le_refl.
Qed.

(* for |x|, |y| <= rho:  |n x^(n-1) c| <= dbound rho n |c|  and
   |y^n c - x^n c - (y - x) n x^(n-1) c| <= ebound rho n |y - x|^2 |c| *)
Fixpoint dbound (rho : R) n : R :=
  match n with O => 0 | S n => npow rho n + rho * dbound rho n end.
Fixpoint ebound (rho : R) n : R :=
  match n with O => 0 | S n => rho * ebound rho n + dbound rho n end.

(* the sums of the bounds, for 2 rho z <= 1 *)
Section Sums.
Variables (rho z : R).
Hypothesis (Hr : 0 <= rho) (Hz : 0 <= z) (Hw : (1 + 1) * (rho * z) <= 1).

Lemma w_nonneg : 0 <= rho * z.
Proof. apply mul_pos_pos; auto. Qed.

(* 2 rho z u <= u  for 0 <= u *)
Lemma half_step u : 0 <= u -> (1 + 1) * (rho * z) * u <= u.
Proof.
  intros U. setoid_replace u with (1 * u) at 2 by ring.
  apply mul_le_le_compat_pos; auto; [apply mul_pos_pos; [apply lt_0_2|apply w_nonneg]|apply le_refl].
Qed.

Lemma four_nonneg : 0 <= (1 + 1) * (1 + 1) * z.
Proof. apply mul_pos_pos; auto. apply mul_pos_pos; apply lt_0_2. Qed.

Lemma geo_bound N : sum (npow (rho * z)) N <= 1 + 1.
Proof.
  induction N; [apply lt_0_2|].
  rewrite sum_S_fun.
  setoid_replace (sum (fun n => npow (rho * z) (S n)) N) with (rho * z * sum (npow (rho * z)) N)
    by (rewrite sum_mult; apply sum_ext; intros; reflexivity).
  apply le_le_plus_le; [apply le_refl|].
  apply (le_trans _ (rho * z * (1 + 1))); [apply mul_le_compat_pos; auto; apply w_nonneg|].
  rewrite mulC. apply Hw.
Qed.

Lemma sp_bound N : sum (fun n => dbound rho n * npow z n) N <= (1 + 1) * (1 + 1) * z.
Proof.
  induction N; [apply four_nonneg|].
  rewrite sum_S_fun.
  setoid_replace (dbound rho 0 * npow z 0 + sum (fun n => dbound rho (S n) * npow z (S n)) N)
    with (z * sum (npow (rho * z)) N + rho * z * sum (fun n => dbound rho n * npow z n) N).
  2: { rewrite !sum_mult, sum_plus. simpl dbound at 1.
       setoid_replace (0 * npow z 0) with (0 : R) by ring. rewrite addC, add0.
       apply sum_ext. intros. simpl. rewrite npow_mult. ring. }
  apply (le_trans _ (z * (1 + 1) + rho * z * ((1 + 1) * (1 + 1) * z))).
  { apply le_le_plus_le; apply mul_le_compat_pos; auto; [apply geo_bound|apply w_nonneg]. }
  setoid_replace (z * (1 + 1) + rho * z * ((1 + 1) * (1 + 1) * z))
    with ((1 + 1) * z + (1 + 1) * (rho * z) * ((1 + 1) * z)) by ring.
  setoid_replace ((1 + 1) * (1 + 1) * z) with ((1 + 1) * z + (1 + 1) * z) by ring.
  apply le_le_plus_le; [apply le_refl|]. apply half_step. apply mul_pos_pos; auto; apply lt_0_2.
Qed.

Lemma se_bound N :
  sum (fun n => ebound rho n * npow z n) N <= (1 + 1) * (1 + 1) * (1 + 1) * (z * z).
Proof.
  induction N.
  { apply mul_pos_pos; [|apply mul_pos_pos; auto].
    apply mul_pos_pos; [apply mul_pos_pos|]; apply lt_0_2. }
  rewrite sum_S_fun.
  setoid_replace (ebound rho 0 * npow z 0 + sum (fun n => ebound rho (S n) * npow z (S n)) N)
    with (z * sum (fun n => dbound rho n * npow z n) N + rho * z * sum (fun n => ebound rho n * npow z n) N).
  2: { rewrite !sum_mult, sum_plus. simpl ebound at 1.
       setoid_replace (0 * npow z 0) with (0 : R) by ring. rewrite addC, add0.
       apply sum_ext. intros. simpl. ring. }
  apply (le_trans _ (z * ((1 + 1) * (1 + 1) * z) + rho * z * ((1 + 1) * (1 + 1) * (1 + 1) * (z * z)))).
  { apply le_le_plus_le; apply mul_le_compat_pos; auto; [apply sp_bound|apply w_nonneg]. }
  setoid_replace (z * ((1 + 1) * (1 + 1) * z) + rho * z * ((1 + 1) * (1 + 1) * (1 + 1) * (z * z)))
    with ((1 + 1) * (1 + 1) * (z * z) + (1 + 1) * (rho * z) * ((1 + 1) * (1 + 1) * (z * z))) by ring.
  setoid_replace ((1 + 1) * (1 + 1) * (1 + 1) * (z * z))
    with ((1 + 1) * (1 + 1) * (z * z) + (1 + 1) * (1 + 1) * (z * z)) by ring.
  apply le_le_plus_le; [apply le_refl|]. apply half_step.
  apply mul_pos_pos; [apply mul_pos_pos; apply lt_0_2|apply mul_pos_pos; auto].
Qed.
End Sums.

(* power series with coefficients in a normed module E over a normed algebra A *)
Section VectorSeries.
Context {A E : Type} `{NormedAlgebra (CR := CR) A} `{NormedSpace (CR := CR) E} `{!NormedModule A E}.

Definition vps_sum (c : nat -> E) (x : A) N : E := vsum (fun n => act_pow x n (c n)) N.
Definition vps_deriv (c : nat -> E) n : E := vscale (ntimes (S n) 1) (c (S n)).
Definition vconverges_to (u : nat -> E) (l : E) :=
  forall eps, Qlt 0%Q eps -> exists N0, forall N, (N0 <= N)%nat -> `|vsub l (u N)| <= inject_Q eps.

Lemma cancel_mid (p q r w : E) : vsub (vsub p q) (vadd (vsub r q) w) == vsub (vsub p r) w.
Proof.
  unfold vsub. rewrite !vopp_vadd, vopp_vopp, vaddA, (vaddC (vopp r) q).
  rewrite <- (vaddA (vopp q) (vadd q (vopp r))), <- (vaddA (vopp q) q), (vaddC (vopp q) q), vaddI, vadd0_l.
  symmetry. apply vaddA.
Qed.

Lemma cancel_end (p r t w : E) : vadd (vsub (vsub p r) t) (vsub t w) == vsub (vsub p r) w.
Proof.
  unfold vsub. rewrite vaddA, <- (vaddA (vopp t) t (vopp w)), (vaddC (vopp t) t), vaddI, vadd0_l.
  reflexivity.
Qed.

Lemma dbound_nonneg rho n : 0 <= rho -> 0 <= dbound rho n.
Proof.
  intros R0; induction n as [|n IH]; simpl; [apply le_refl|].
  setoid_replace (0 : R) with (0 + 0 : R) by ring.
  apply le_le_plus_le; [apply npow_pos, R0|apply mul_pos_pos; auto].
Qed.

Lemma ebound_nonneg rho n : 0 <= rho -> 0 <= ebound rho n.
Proof.
  intros R0; induction n as [|n IH]; simpl; [apply le_refl|].
  setoid_replace (0 : R) with (0 + 0 : R) by ring.
  apply le_le_plus_le; [apply mul_pos_pos; auto|apply dbound_nonneg, R0].
Qed.

Section Bounds.
Variables (rho : R) (x y : A).
Hypothesis (Hx : `|x| <= rho) (Hy : `|y| <= rho).

Lemma rho_nonneg : 0 <= rho.
Proof. apply (le_trans _ _ _ (norm_nonneg x) Hx). Qed.

(* dact n c = n x^(n-1) c *)
Fixpoint dact n (c : E) : E := match n with O => vzero | S n => vadd (act_pow x n c) (act x (dact n c)) end.

Lemma dact_S n c : dact (S n) c == vscale (ntimes (S n) 1) (act_pow x n c).
Proof.
  induction n as [|n IH].
  - cbn [dact act_pow ntimes]. rewrite act_vzero_r, vadd0, add0. symmetry. apply vscale1.
  - change (dact (S (S n)) c) with (vadd (act_pow x (S n) c) (act x (dact (S n) c))).
    rewrite IH, act_vscale_r. change (ntimes (S (S n)) (1 : R)) with ((1 : R) + ntimes (S n) (1 : R)).
    rewrite vscale_addl, vscale1. reflexivity.
Qed.

Lemma dact_bound n c : `|dact n c| <= dbound rho n * `|c|.
Proof.
  pose proof rho_nonneg as R0. induction n as [|n IH]; simpl.
  - rewrite norm_vzero. setoid_replace (0 * `|c|) with (0 : R) by ring. apply le_refl.
  - apply (le_trans _ _ _ (norm_triangle _ _)).
    setoid_replace ((npow rho n + rho * dbound rho n) * `|c|) with (npow rho n * `|c| + rho * (dbound rho n * `|c|)) by ring.
    apply le_le_plus_le; [apply act_pow_bound; auto|].
    apply (le_trans _ _ _ (norm_act _ _)). apply mul_le_le_compat_pos; auto; apply norm_nonneg.
Qed.

Lemma err_bound n c :
  `|vsub (vsub (act_pow y n c) (act_pow x n c)) (act (vsub y x) (dact n c))|
  <= ebound rho n * (`|vsub y x| * `|vsub y x|) * `|c|.
Proof.
  pose proof rho_nonneg as R0. set (h := vsub y x).
  induction n as [|n IH].
  - cbn [act_pow dact ebound]. rewrite act_vzero_r, vsub_diag, vsub_diag, norm_vzero.
    setoid_replace (0 * (`|h| * `|h|) * `|c|) with (0 : R) by ring. apply le_refl.
  - set (P := act_pow y n c). set (Q := act_pow x n c). set (D := dact n c).
    assert (Eq : vsub (vsub (act_pow y (S n) c) (act_pow x (S n) c)) (act h (dact (S n) c))
                 == vadd (act y (vsub (vsub P Q) (act h D))) (act h (act h D))).
    { change (vsub (vsub (act y P) (act x Q)) (act h (vadd Q (act x D)))
              == vadd (act y (vsub (vsub P Q) (act h D))) (act h (act h D))).
      rewrite act_vadd_r, (act_comm h x D). unfold h at 1. rewrite act_vsub_l.
      rewrite (cancel_mid (act y P) (act x Q) (act y Q) (act x (act h D))).
      rewrite !act_vsub_r. unfold h at 3. rewrite act_vsub_l.
      symmetry. apply cancel_end. }
    rewrite Eq. apply (le_trans _ _ _ (norm_triangle _ _)). cbn [ebound].
    setoid_replace ((rho * ebound rho n + dbound rho n) * (`|h| * `|h|) * `|c|)
      with (rho * (ebound rho n * (`|h| * `|h|) * `|c|) + `|h| * (`|h| * (dbound rho n * `|c|))) by ring.
    apply le_le_plus_le.
    + apply (le_trans _ _ _ (norm_act _ _)). apply mul_le_le_compat_pos; auto; apply norm_nonneg.
    + apply (le_trans _ _ _ (norm_act _ _)). apply mul_le_compat_pos; [apply norm_nonneg|].
      apply (le_trans _ _ _ (norm_act _ _)). apply mul_le_compat_pos; [apply norm_nonneg|]. apply dact_bound.
Qed.
End Bounds.

Section Main.
Variables (c : nat -> E) (K z rho : R).
Hypothesis (HK : 0 <= K) (Hz : 0 <= z) (Hr : 0 <= rho) (Hw : (1 + 1) * (rho * z) <= 1).
Hypothesis Hc : forall n, `|c n| <= K * npow z n.

(* the constant of the error bound *)
Definition ps_lip := K * ((1 + 1) * (1 + 1) * (1 + 1) * (z * z)).

(* the error of the partial sums *)
Lemma partial_err x y N : `|x| <= rho -> `|y| <= rho ->
  `|vsub (vsub (vps_sum c y (S N)) (vps_sum c x (S N))) (act (vsub y x) (vps_sum (vps_deriv c) x N))|
  <= ps_lip * (`|vsub y x| * `|vsub y x|).
Proof.
  intros Bx By.
  assert (D : vps_sum (vps_deriv c) x N == vsum (fun n => dact x n (c n)) (S N)).
  { unfold vps_sum, vps_deriv. rewrite vsum_S_fun. change (dact x 0 (c 0%nat)) with (vzero : E). rewrite vadd0_l.
    apply vsum_ext. intros i _. rewrite dact_S. apply act_pow_vscale. }
  rewrite D. unfold vps_sum. rewrite act_vsum_r, <- !vsum_vsub.
  apply (le_trans _ _ _ (norm_vsum _ _)).
  apply (le_trans _ (sum (fun n => (`|vsub y x| * `|vsub y x|) * (K * (ebound rho n * npow z n))) (S N))).
  { apply sum_le. intros i _. apply (le_trans _ _ _ (err_bound rho x y Bx By i (c i))).
    setoid_replace (`|vsub y x| * `|vsub y x| * (K * (ebound rho i * npow z i)))
      with (ebound rho i * (`|vsub y x| * `|vsub y x|) * (K * npow z i)) by ring.
    apply mul_le_compat_pos; [|apply Hc].
    apply mul_pos_pos; [apply ebound_nonneg, Hr|apply mul_pos_pos; apply norm_nonneg]. }
  rewrite <- sum_mult, <- sum_mult, (mulC ps_lip).
  apply mul_le_compat_pos; [apply mul_pos_pos; apply norm_nonneg|].
  apply mul_le_compat_pos; auto. apply se_bound; auto.
Qed.

Definition ps_mod (eps : Q) : Q := (eps / (qupper ps_lip + 1))%Q.

Variables (D : A -> Prop) (s s' : A -> E).
Hypothesis HD : forall x, D x -> `|x| <= rho.
Hypothesis Hs : forall x, D x -> vconverges_to (vps_sum c x) (s x).
Hypothesis Hs' : forall x, D x -> vconverges_to (vps_sum (vps_deriv c) x) (s' x).

Theorem ps_derivative : is_derivative_on D s s'.
Proof.
  pose proof (nat_Q_nonneg (upper ps_lip)) as L0.
  intros eps He. exists (ps_mod eps). split; [apply mod_facts; auto|].
  intros x y Hx Hy Hd.
  set (L := qupper ps_lip) in *. set (r := `|vsub y x|).
  assert (Bx := HD x Hx). assert (By := HD y Hy).
  destruct (mod_facts eps L He L0) as [_ ML].
  (* L |y - x| <= eps and |y - x| <= 2 upper(rho) *)
  assert (LR : inject_Q L * r <= inject_Q eps).
  { apply (le_trans _ (inject_Q L * inject_Q (ps_mod eps))).
    - apply mul_le_compat_pos; auto. apply inject_Q_nonneg; auto.
    - rewrite <- archimedean.Qmult. apply archimedean.Qle. exact ML. }
  set (rq := qupper rho).
  assert (R2 : r <= inject_Q (2 * rq)%Q).
  { unfold r. apply (le_trans _ _ _ (norm_vsub_le _ _)).
    setoid_replace (inject_Q (2 * rq)%Q) with (inject_Q rq + inject_Q rq)
      by (rewrite <- archimedean.Qplus; apply injectQ_proper; unfold SetoidClass.equiv; simpl; ring).
    apply le_le_plus_le; apply (le_trans _ rho); auto; apply qupper_spec. }
  (* it suffices to show the bound up to every eta > 0 *)
  apply le_closed. intros eta Heta.
  destruct (split_facts eta rq Heta (nat_Q_nonneg _)) as [T1 [T3 ST]].
  set (t1 := (eta / 3)%Q) in *. set (t3 := (eta / (3 * (2 * rq + 1)))%Q) in *.
  destruct (Hs y Hy t1 T1) as [N1 HN1]. destruct (Hs x Hx t1 T1) as [N2 HN2].
  destruct (Hs' x Hx t3 T3) as [N3 HN3].
  set (N := Nat.max N1 (Nat.max N2 N3)).
  specialize (HN1 (S N) ltac:(lia)). specialize (HN2 (S N) ltac:(lia)).
  specialize (HN3 N ltac:(lia)).
  pose proof (partial_err x y N Bx By) as PE. fold r in PE.
  rewrite (act_approx (s y) (s x) (s' x) (vps_sum c y (S N)) (vps_sum c x (S N)) (vps_sum (vps_deriv c) x N)).
  apply (le_trans _ (inject_Q t1 + (inject_Q t1 + (inject_Q t3 * r + inject_Q L * (r * r))))).
  { setoid_replace (inject_Q t1 + (inject_Q t1 + (inject_Q t3 * r + inject_Q L * (r * r))))
      with ((inject_Q t1 + inject_Q t1 + inject_Q t3 * r) + inject_Q L * (r * r)) by ring.
    apply (le_trans _ _ _ (norm_triangle _ _)). apply le_le_plus_le.
    - apply (le_trans _ _ _ (norm_vsub_le _ _)). apply le_le_plus_le.
      + apply (le_trans _ _ _ (norm_vsub_le _ _)). apply le_le_plus_le; auto.
      + apply (le_trans _ _ _ (norm_act _ _)). rewrite mulC.
        apply mul_le_le_compat_pos; [apply norm_nonneg|apply norm_nonneg|exact HN3|apply le_refl].
    - apply (le_trans _ _ _ PE). rewrite (mulC ps_lip), (mulC (inject_Q L)).
      apply mul_le_compat_pos; [apply mul_pos_pos; apply norm_nonneg|apply qupper_spec]. }
  apply (le_trans _ ((inject_Q t1 + (inject_Q t1 + inject_Q (t3 * (2 * rq))%Q)) + inject_Q eps * r)).
  { setoid_replace (inject_Q t1 + (inject_Q t1 + (inject_Q t3 * r + inject_Q L * (r * r))))
      with ((inject_Q t1 + (inject_Q t1 + inject_Q t3 * r)) + r * (inject_Q L * r)) by ring.
    apply le_le_plus_le.
    - apply le_le_plus_le; [apply le_refl|]. apply le_le_plus_le; [apply le_refl|].
      rewrite archimedean.Qmult. apply mul_le_compat_pos; auto.
      apply inject_Q_nonneg, Qlt_le_weak; auto.
    - rewrite (mulC (inject_Q eps)). apply mul_le_compat_pos; [apply norm_nonneg|exact LR]. }
  rewrite addC. apply le_le_plus_le; [apply le_refl|].
  rewrite <- !archimedean.Qplus. apply archimedean.Qle. exact ST.
Qed.
End Main.
End VectorSeries.
End PowerSeriesDerivative.

(* Sums and Cauchy products of series with explicit geometric bounds, with values in a
   normed space E.  geo_series a K q v says: |a_n| <= K q^n and |v - sum_(n<M) a_n| <= K q^M / (1 - q)
   for all n, M, with a rational ratio 0 <= q < 1.  Such series converge to v; the
   class is closed under sums (same q) and, in a normed algebra, under Cauchy products (with
   the ratio (1 + q) / 2).  All bounds are explicit, so no limits are taken in the proofs. *)

(* rational facts *)
Definition cq (q : Q) : Q := Qinv (1 - q).
Definition qmid (q : Q) : Q := ((1 + q) * Qmake 1 2)%Q.
Definition econst (q : Q) : Q := ((1 + q) * cq q)%Q.
Definition dconst (q : Q) : Q := (cq q + econst q)%Q.

Lemma cq_spec q : (q < 1)%Q -> Qeq ((1 - q) * cq q) 1 /\ (0 < cq q)%Q.
Proof. intros. unfold cq. split; [apply Qmult_inv_r; intro; lra|apply Qinv_lt_0_compat; lra]. Qed.

Lemma cq_ge1 q : (0 <= q)%Q -> (q < 1)%Q -> (1 <= cq q)%Q.
Proof. intros. destruct (cq_spec q H0) as [E P]. set (c := cq q) in *. clearbody c. nra. Qed.

(* (n + 1) s^n (1 - s) <= 1 *)
Lemma key_bound s n : (0 <= s)%Q -> (s < 1)%Q -> ((qnat n + 1) * qpow s n * (1 - s) <= 1)%Q.
Proof.
  intros S0 S1. induction n.
  - unfold qnat. change (inject_Z (Z.of_nat 0)) with 0%Q. simpl qpow. lra.
  - rewrite qnat_S. simpl qpow.
    pose proof (qpow_le1 s (S n) S0 ltac:(lra)) as P. simpl in P.
    pose proof (qpow_nonneg s n S0).
    set (X := qpow s n) in *. set (m := qnat n) in *. clearbody X m.
    assert (H1 : (0 <= s * (1 - (m + 1) * X * (1 - s)))%Q) by (apply Qmult_le_0_compat; lra).
    assert (H2 : (0 <= (1 - s) * (1 - s * X))%Q) by (apply Qmult_le_0_compat; lra).
    lra.
Qed.

Lemma qmid_facts q : (0 <= q)%Q -> (q < 1)%Q ->
  (q < qmid q)%Q /\ (qmid q < 1)%Q /\ (0 < qmid q)%Q /\ (cq (qmid q) == 2 * cq q)%Q.
Proof.
  intros. unfold qmid. repeat split; try lra.
  unfold cq. field. split; intro; lra.
Qed.

(* (n + 1) q^n <= E q'^n  with  q' = (1 + q) / 2,  E = (1 + q) / (1 - q) *)
Lemma conv_bound q n : (0 <= q)%Q -> (q < 1)%Q ->
  ((qnat n + 1) * qpow q n <= econst q * qpow (qmid q) n)%Q.
Proof.
  intros Q0 Q1. destruct (qmid_facts q Q0 Q1) as [M0 [M1 [M2 _]]].
  set (q' := qmid q) in *.
  set (s := (q * Qinv q')%Q).
  assert (I : (q' * Qinv q' == 1)%Q) by (apply Qmult_inv_r; intro; lra).
  assert (Es : (q == s * q')%Q) by (unfold s; rewrite <- Qmult_assoc, (Qmult_comm (Qinv q')), I; ring).
  assert (S0 : (0 <= s)%Q) by (unfold s; apply Qmult_le_0_compat; [auto|apply Qlt_le_weak, Qinv_lt_0_compat; auto]).
  assert (E1 : ((1 - s) * econst q == 1)%Q).
  { unfold s, econst, cq, q', qmid. field. split; intro; lra. }
  clearbody s q'.
  assert (S1 : (s < 1)%Q) by nra.
  pose proof (key_bound s n S0 S1) as K.
  rewrite (qpow_eq _ _ n Es), qpow_mul.
  pose proof (qpow_nonneg s n S0). pose proof (qpow_nonneg q' n ltac:(lra)). pose proof (qnat_nonneg n).
  set (X := qpow s n) in *. set (Y := qpow q' n) in *. set (m := qnat n) in *. set (e := econst q) in *.
  clearbody X Y m e.
  assert (B : ((m + 1) * X <= e)%Q).
  { assert (H4 : (0 <= e * (1 - (m + 1) * X * (1 - s)))%Q).
    { apply Qmult_le_0_compat; [nra|lra]. }
    nra. }
  assert (H5 : (0 <= Y * (e - (m + 1) * X))%Q) by (apply Qmult_le_0_compat; lra).
  nra.
Qed.

Lemma cq_mono q q' : (0 <= q)%Q -> (q <= q')%Q -> (q' < 1)%Q -> (cq q <= cq q')%Q.
Proof.
  intros. destruct (cq_spec q ltac:(lra)) as [E P]. destruct (cq_spec q' H1) as [E' P'].
  set (c := cq q) in *. set (c' := cq q') in *. clearbody c c'.
  assert (H2 : (0 <= c * (c' * (q' - q)))%Q) by (repeat apply Qmult_le_0_compat; lra).
  nra.
Qed.

(* the tail bound of a Cauchy product: c (c + M) q^M <= D q'^M c(q') *)
Lemma tail_bound q M : (0 <= q)%Q -> (q < 1)%Q ->
  (cq q * (cq q + qnat M) * qpow q M <= dconst q * qpow (qmid q) M * cq (qmid q))%Q.
Proof.
  intros Q0 Q1. destruct (qmid_facts q Q0 Q1) as [M0 [M1 [M2 Ec]]].
  pose proof (conv_bound q M Q0 Q1) as C.
  pose proof (qpow_mono q (qmid q) M Q0 ltac:(lra)) as Mo.
  pose proof (cq_ge1 q Q0 Q1). pose proof (qnat_nonneg M). pose proof (qpow_nonneg q M Q0).
  assert (E0 : (0 <= econst q)%Q) by (unfold econst; apply Qmult_le_0_compat; lra).
  pose proof (qpow_nonneg (qmid q) M ltac:(lra)).
  rewrite Ec. unfold dconst.
  set (c := cq q) in *. set (e := econst q) in *. set (X := qpow q M) in *.
  set (Y := qpow (qmid q) M) in *. set (m := qnat M) in *. clearbody c e X Y m.
  assert (H3 : (0 <= c * (Y - X))%Q) by (apply Qmult_le_0_compat; lra).
  assert (H4 : (0 <= c * (e * Y - (m + 1) * X))%Q) by (apply Qmult_le_0_compat; lra).
  assert (H5 : (0 <= c * X)%Q) by (apply Qmult_le_0_compat; lra).
  assert (H6 : (0 <= c * (c * Y + e * Y))%Q).
  { apply Qmult_le_0_compat; [lra|]. nra. }
  nra.
Qed.

(* K q^M / (1 - q) becomes small *)
Lemma geo_small Kq q eps : (0 <= Kq)%Q -> (0 <= q)%Q -> (q < 1)%Q -> (0 < eps)%Q ->
  exists N, forall M, (N <= M)%nat -> (Kq * (qpow q M * cq q) <= eps)%Q.
Proof.
  intros K0 Q0 Q1 He. destruct (cq_spec q Q1) as [E P].
  destruct (Qarchimedean (Kq * cq q * cq q * Qinv eps)) as [p Hp].
  exists (Pos.to_nat p). intros M HM.
  assert (Pm : (Qmake (Z.pos p) 1 <= qnat M)%Q).
  { change (inject_Z (Z.pos p) <= inject_Z (Z.of_nat M))%Q. rewrite <- Zle_Qle, <- positive_nat_Z. lia. }
  assert (Ie : (eps * Qinv eps == 1)%Q) by (apply Qmult_inv_r; intro; lra).
  assert (IE : (0 < Qinv eps)%Q) by (apply Qinv_lt_0_compat; auto).
  pose proof (key_bound q M Q0 Q1) as Kb. pose proof (qpow_nonneg q M Q0). pose proof (qnat_nonneg M).
  set (c := cq q) in *. set (X := qpow q M) in *. set (m := qnat M) in *. set (ie := Qinv eps) in *.
  set (pp := Qmake (Z.pos p) 1) in *. clearbody c X m ie pp.
  (* (m + 1) Kq X c <= Kq c c  and  Kq c c < (m + 1) eps *)
  assert (H1 : (0 <= Kq * c * c * (1 - (m + 1) * X * (1 - q)))%Q).
  { apply Qmult_le_0_compat; [|lra]. repeat apply Qmult_le_0_compat; lra. }
  assert (H1' : ((m + 1) * (Kq * X * c) * ((1 - q) * c) == (m + 1) * (Kq * X * c))%Q)
    by (rewrite E; ring).
  assert (H2 : ((m + 1) * (Kq * X * c) <= Kq * c * c)%Q) by lra.
  assert (H3 : (Kq * c * c < (m + 1) * eps)%Q).
  { assert (H4 : (Kq * c * c * ie * eps == Kq * c * c)%Q).
    { transitivity (Kq * c * c * (eps * ie))%Q; [ring|]. rewrite Ie. ring. }
    assert (H5 : (0 < (pp - Kq * c * c * ie) * eps)%Q) by (apply Qmult_lt_0_compat; lra).
    nra. }
  assert (H6 : (0 < m + 1)%Q) by lra.
  nra.
Qed.

Section GeoSeries.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Lemma iq_eq x y : (x == y)%Q -> inject_Q x == inject_Q y.
Proof. intros. apply injectQ_proper. exact H. Qed.

Lemma scale_le K x y : 0 <= K -> (x <= y)%Q -> K * inject_Q x <= K * inject_Q y.
Proof. intros. apply mul_le_compat_pos; auto. apply archimedean.Qle; auto. Qed.

Lemma sum_const (x : R) N : sum (fun _ => x) N == inject_Q (qnat N) * x.
Proof.
  induction N.
  - unfold sum. simpl. unfold qnat. simpl. rewrite Q0. ring.
  - rewrite sum_S, IHN, (iq_eq _ _ (qnat_S N)), archimedean.Qplus, Q1. ring.
Qed.

Lemma geo_sum_le K q M k : 0 <= K -> (0 <= q)%Q -> (q < 1)%Q ->
  sum (fun j => K * inject_Q (qpow q (M + j))) k <= K * inject_Q (qpow q M * cq q)%Q.
Proof.
  intros K0 Q0 Q1'. destruct (cq_spec q Q1') as [Ec Pc].
  (* sum_(j<k) q^(M+j) + q^(M+k) / (1-q) = q^M / (1-q) *)
  assert (I : sum (fun j => K * inject_Q (qpow q (M + j))) k + K * inject_Q (qpow q (M + k) * cq q)%Q
              == K * inject_Q (qpow q M * cq q)%Q).
  { induction k.
    - unfold sum. simpl. rewrite Nat.add_0_r. ring.
    - rewrite sum_S, <- IHk, Nat.add_succ_r.
      rewrite (iq_eq (qpow q (S (M + k)) * cq q) (qpow q (M + k) * cq q - qpow q (M + k))%Q).
      2: { simpl qpow. set (u := qpow q (M + k)). set (c := cq q) in *.
           transitivity (u * c - u * ((1 - q) * c))%Q; [ring|]. rewrite Ec. ring. }
      unfold Qminus. rewrite archimedean.Qplus, (archimedean.Qneg (qpow q (M + k))). ring. }
  rewrite <- I. setoid_replace (sum (fun j => K * inject_Q (qpow q (M + j))) k)
    with (sum (fun j => K * inject_Q (qpow q (M + j))) k + 0) at 1 by ring.
  apply le_le_plus_le; [apply le_refl|]. apply mul_pos_pos; auto. apply inject_Q_nonneg.
  apply Qmult_le_0_compat; [apply qpow_nonneg; auto|lra].
Qed.

Section Space.
Context {E : Type} `{NormedSpace (CR := CR) E}.

Definition geo_series (a : nat -> E) (K : R) (q : Q) (v : E) :=
  (0 <= q)%Q /\ (q < 1)%Q /\ 0 <= K /\
  (forall n, `|a n| <= K * inject_Q (qpow q n)) /\
  (forall M, `|vsub v (vsum a M)| <= K * inject_Q (qpow q M * cq q)%Q).

Lemma geo_ext a b K q v w : (forall n, a n == b n) -> v == w -> geo_series a K q v -> geo_series b K q w.
Proof.
  intros Hab Ev [Q0 [Q1' [K0 [C T]]]]. repeat split; auto.
  - intros n. rewrite <- Hab. apply C.
  - intros M. rewrite <- Ev, <- (vsum_ext a b M) by (intros; apply Hab). apply T.
Qed.

Lemma geo_weaken a K q q' v : (q <= q')%Q -> (q' < 1)%Q -> geo_series a K q v -> geo_series a K q' v.
Proof.
  intros Qq Q1' [Q0 [_ [K0 [C T]]]]. repeat split; auto; try lra.
  - intros n. apply (le_trans _ _ _ (C n)). apply mul_le_compat_pos; [exact K0|].
    apply archimedean.Qle, qpow_mono; lra.
  - intros M. apply (le_trans _ _ _ (T M)). apply mul_le_compat_pos; [exact K0|].
    apply archimedean.Qle. pose proof (qpow_mono q q' M Q0 Qq). pose proof (qpow_nonneg q M Q0).
    pose proof (cq_mono q q' Q0 Qq Q1'). destruct (cq_spec q ltac:(lra)) as [_ P].
    set (a1 := qpow q M) in *. set (a2 := qpow q' M) in *. set (c1 := cq q) in *. set (c2 := cq q') in *.
    clearbody a1 a2 c1 c2. nra.
Qed.

Lemma geo_converges a K q v : geo_series a K q v -> vconverges_to (vsum a) v.
Proof.
  intros [Q0 [Q1' [K0 [C T]]]] eps He.
  destruct (geo_small (qupper K) q eps (nat_Q_nonneg _) Q0 Q1' He) as [N HN].
  exists N. intros M HM. apply (le_trans _ _ _ (T M)).
  apply (le_trans _ (inject_Q (qupper K) * inject_Q (qpow q M * cq q)%Q)).
  - rewrite (mulC K), (mulC (inject_Q (qupper K))). apply mul_le_compat_pos; [|apply qupper_spec].
    apply inject_Q_nonneg. pose proof (qpow_nonneg q M Q0). destruct (cq_spec q Q1') as [_ P].
    apply Qmult_le_0_compat; lra.
  - rewrite <- archimedean.Qmult. apply archimedean.Qle. apply HN. auto.
Qed.

Lemma geo_const c q : (0 <= q)%Q -> (q < 1)%Q ->
  geo_series (fun n => match n with O => c | S _ => vzero end) (`|c|) q c.
Proof.
  intros Q0 Q1'. pose proof (cq_ge1 q Q0 Q1'). repeat split; auto; [apply norm_nonneg| |].
  - intros [|n].
    + simpl. rewrite Q1, mul1. apply le_refl.
    + rewrite norm_vzero. apply mul_pos_pos; [apply norm_nonneg|].
      apply inject_Q_nonneg, qpow_nonneg; auto.
  - intros [|M].
    + simpl. unfold vsub. rewrite vopp_vzero, vadd0.
      apply (le_trans _ (`|c| * inject_Q 1)); [rewrite Q1, mul1; apply le_refl|].
      apply scale_le; [apply norm_nonneg|]. simpl qpow. lra.
    + rewrite vsum_S_fun. cbn beta iota.
      rewrite vsum_vzero, vadd0, vsub_diag, norm_vzero.
      apply mul_pos_pos; [apply norm_nonneg|].
      apply inject_Q_nonneg. apply Qmult_le_0_compat; [apply qpow_nonneg; auto|lra].
Qed.

Lemma geo_add a b K1 K2 q va vb : geo_series a K1 q va -> geo_series b K2 q vb ->
  geo_series (fun n => vadd (a n) (b n)) (K1 + K2) q (vadd va vb).
Proof.
  intros [Q0 [Q1' [K10 [C1 T1]]]] [_ [_ [K20 [C2 T2]]]].
  repeat split; auto.
  - setoid_replace (0 : R) with (0 + 0 : R) by ring. apply le_le_plus_le; auto.
  - intros n. apply (le_trans _ _ _ (norm_triangle _ _)).
    setoid_replace ((K1 + K2) * inject_Q (qpow q n))
      with (K1 * inject_Q (qpow q n) + K2 * inject_Q (qpow q n)) by ring.
    apply le_le_plus_le; auto.
  - intros M. rewrite vsum_vadd, vsub_vadd.
    apply (le_trans _ _ _ (norm_triangle _ _)).
    setoid_replace ((K1 + K2) * inject_Q (qpow q M * cq q)%Q)
      with (K1 * inject_Q (qpow q M * cq q)%Q + K2 * inject_Q (qpow q M * cq q)%Q) by ring.
    apply le_le_plus_le; auto.
Qed.

(* a series with |a_n| <= K q^n converging to v is a geometric series with limit v *)
Lemma geo_of_limit a K q v : (0 <= q)%Q -> (q < 1)%Q -> 0 <= K ->
  (forall n, `|a n| <= K * inject_Q (qpow q n)) -> vconverges_to (vsum a) v -> geo_series a K q v.
Proof.
  intros Q0 Q1' K0 C L. repeat split; auto. intros M. apply le_closed. intros eps He.
  destruct (L eps He) as [N0 HN]. specialize (HN (M + N0)%nat ltac:(lia)).
  rewrite vsum_split in HN.
  rewrite (vsub_split v (vadd (vsum a M) (vsum (fun j => a (M + j)%nat) N0)) (vsum a M)), vsub_vadd_l.
  apply (le_trans _ _ _ (norm_triangle _ _)). rewrite addC. apply le_le_plus_le; auto.
  apply (le_trans _ _ _ (norm_vsum _ _)).
  apply (le_trans _ (sum (fun j => K * inject_Q (qpow q (M + j))) N0)); [apply sum_le; intros; apply C|].
  apply geo_sum_le; auto.
Qed.
End Space.

Section Algebra.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Add Ring ERing : (ComSemiRingTheory (A := E)).

(* the Cauchy product *)
Definition cprod (a b : nat -> E) n := vsum (fun k => mul (a k) (b (n - k)%nat)) (S n).

Lemma mertens a b M : vsum (cprod a b) M == vsum (fun k => mul (a k) (vsum b (M - k)%nat)) M.
Proof.
  induction M as [|M IH]; [reflexivity|].
  rewrite vsum_S, IH. unfold cprod.
  rewrite (vsum_S (fun k => mul (a k) (vsum b (S M - k)%nat))).
  rewrite (vsum_ext (fun k => mul (a k) (vsum b (S M - k)%nat))
             (fun k => vadd (mul (a k) (vsum b (M - k)%nat)) (mul (a k) (b (M - k)%nat)))).
  2: { intros k Hk. replace (S M - k)%nat with (S (M - k)) by lia. rewrite vsum_S, mul_vadd_r. reflexivity. }
  rewrite vsum_vadd. replace (S M - M)%nat with 1%nat by lia.
  rewrite (vsum_S (fun k => mul (a k) (b (M - k)%nat))). replace (M - M)%nat with 0%nat by lia.
  rewrite !vaddA. apply vadd_proper; [reflexivity|]. apply vadd_proper; [reflexivity|].
  rewrite vsum_S_fun. simpl vsum. rewrite vadd0. reflexivity.
Qed.

Lemma geo_mul a b K1 K2 q va vb : geo_series a K1 q va -> geo_series b K2 q vb ->
  geo_series (cprod a b) (K1 * K2 * inject_Q (dconst q)) (qmid q) (mul va vb).
Proof.
  intros [Q0 [Q1' [K10 [C1 T1]]]] [_ [_ [K20 [C2 T2]]]].
  destruct (qmid_facts q Q0 Q1') as [M0 [M1 [M2 Ec]]].
  destruct (cq_spec q Q1') as [Ecq Pc]. pose proof (cq_ge1 q Q0 Q1') as Cge.
  assert (E0 : (0 <= econst q)%Q) by (unfold econst; apply Qmult_le_0_compat; lra).
  assert (D0 : (0 <= dconst q)%Q) by (unfold dconst; lra).
  assert (KK : 0 <= K1 * K2) by (apply mul_pos_pos; auto).
  assert (P : forall (x : nat -> E) (r : Q) k m, (0 <= r)%Q -> (k <= m)%nat ->
                (forall j, `|x j| <= K2 * inject_Q (qpow q j * r)%Q) ->
                `|mul (a k) (x (m - k)%nat)| <= K1 * K2 * inject_Q (qpow q m * r)%Q).
  { intros x r k m R0 Hk Hx. apply (le_trans _ _ _ (norm_mul _ _)).
    apply (le_trans _ ((K1 * inject_Q (qpow q k)) * (K2 * inject_Q (qpow q (m - k) * r)%Q))).
    - apply mul_le_le_compat_pos; auto; apply norm_nonneg.
    - setoid_replace ((K1 * inject_Q (qpow q k)) * (K2 * inject_Q (qpow q (m - k) * r)%Q))
        with (K1 * K2 * (inject_Q (qpow q k) * inject_Q (qpow q (m - k) * r)%Q)) by ring.
      rewrite <- archimedean.Qmult. apply scale_le; auto.
      rewrite Qmult_assoc, <- qpow_add. replace (k + (m - k))%nat with m by lia. lra. }
  repeat split; try lra.
  - apply mul_pos_pos; auto. apply inject_Q_nonneg; auto.
  - intros n. unfold cprod. apply (le_trans _ _ _ (norm_vsum _ _)).
    apply (le_trans _ (sum (fun _ => K1 * K2 * inject_Q (qpow q n * 1)%Q) (S n))).
    { apply sum_le. intros k Hk. apply (P b 1%Q); [discriminate|lia|].
      intros j. rewrite (iq_eq _ (qpow q j)) by ring. apply C2. }
    rewrite sum_const.
    setoid_replace (inject_Q (qnat (S n)) * (K1 * K2 * inject_Q (qpow q n * 1)%Q))
      with (K1 * K2 * inject_Q (qnat (S n) * (qpow q n * 1))%Q)
      by (rewrite (archimedean.Qmult (qnat (S n))); ring).
    setoid_replace (K1 * K2 * inject_Q (dconst q) * inject_Q (qpow (qmid q) n))
      with (K1 * K2 * inject_Q (dconst q * qpow (qmid q) n)%Q)
      by (rewrite (archimedean.Qmult (dconst q)); ring).
    apply scale_le; auto. rewrite qnat_S.
    pose proof (conv_bound q n Q0 Q1'). pose proof (qpow_nonneg (qmid q) n ltac:(lra)).
    unfold dconst. nra.
  - intros M.
    assert (Vb : `|vb| <= K2 * inject_Q (qpow q 0 * cq q)%Q).
    { pose proof (T2 0%nat) as T. simpl vsum in T. unfold vsub in T.
      rewrite vopp_vzero, vadd0 in T. exact T. }
    rewrite mertens.
    assert (D : vsub (mul va vb) (vsum (fun k => mul (a k) (vsum b (M - k)%nat)) M)
                == vadd (mul vb (vsub va (vsum a M)))
                        (vsum (fun k => mul (a k) (vsub vb (vsum b (M - k)%nat))) M)).
    { rewrite (vsum_ext (fun k => mul (a k) (vsub vb (vsum b (M - k)%nat)))
                 (fun k => vsub (mul vb (a k)) (mul (a k) (vsum b (M - k)%nat))))
        by (intros k _; rewrite mul_vsub_r, mulC; reflexivity).
      rewrite vsum_vsub, <- mul_vsum_r, mul_vsub_r, mulC.
      apply vsub_split. }
    rewrite D.
    apply (le_trans _ _ _ (norm_triangle _ _)).
    apply (le_trans _ (K1 * K2 * inject_Q (cq q * (qpow q M * cq q))%Q +
                       K1 * K2 * inject_Q (qnat M * (qpow q M * cq q))%Q)).
    { apply le_le_plus_le.
      - apply (le_trans _ _ _ (norm_mul _ _)).
        apply (le_trans _ ((K2 * inject_Q (qpow q 0 * cq q)%Q) * (K1 * inject_Q (qpow q M * cq q)%Q))).
        + apply mul_le_le_compat_pos; auto; apply norm_nonneg.
        + setoid_replace ((K2 * inject_Q (qpow q 0 * cq q)%Q) * (K1 * inject_Q (qpow q M * cq q)%Q))
            with (K1 * K2 * (inject_Q (qpow q 0 * cq q)%Q * inject_Q (qpow q M * cq q)%Q)) by ring.
          rewrite <- archimedean.Qmult. apply scale_le; auto. simpl qpow. lra.
      - apply (le_trans _ _ _ (norm_vsum _ _)).
        apply (le_trans _ (sum (fun _ => K1 * K2 * inject_Q (qpow q M * cq q)%Q) M)).
        { apply sum_le. intros k Hk. apply (P (fun j => vsub vb (vsum b j)) (cq q)); [lra|lia|].
          intros j. apply T2. }
        rewrite sum_const.
        setoid_replace (K1 * K2 * inject_Q (qnat M * (qpow q M * cq q))%Q)
          with (inject_Q (qnat M) * (K1 * K2 * inject_Q (qpow q M * cq q)%Q))
          by (rewrite (archimedean.Qmult (qnat M)); ring).
        apply le_refl. }
    setoid_replace (K1 * K2 * inject_Q (cq q * (qpow q M * cq q))%Q +
                    K1 * K2 * inject_Q (qnat M * (qpow q M * cq q))%Q)
      with (K1 * K2 * inject_Q (cq q * (qpow q M * cq q) + qnat M * (qpow q M * cq q))%Q)
      by (rewrite archimedean.Qplus; ring).
    setoid_replace (K1 * K2 * inject_Q (dconst q) * inject_Q (qpow (qmid q) M * cq (qmid q))%Q)
      with (K1 * K2 * inject_Q (dconst q * (qpow (qmid q) M * cq (qmid q)))%Q)
      by (rewrite (archimedean.Qmult (dconst q)); ring).
    apply scale_le; auto. pose proof (tail_bound q M Q0 Q1'). lra.
Qed.
End Algebra.
End GeoSeries.

(* the truncation error of a series whose terms decay geometrically *)
Section GeometricTail.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring GTRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.
Context {E : Type} `{BanachSpace (CR := CR) E}.

(* with |a_n| <= K th^n and 2 th <= 1:  |s_m - s_N| <= 2 K th^N - 2 K th^m for m >= N *)
Lemma geometric_partial_diff (a : nat -> E) (K th : R) N m :
  0 <= th -> (1 + 1) * th <= 1 -> (forall n, `|a n| <= K * npow th n) -> (N <= m)%nat ->
  `|vsub (vsum a m) (vsum a N)| <= (1 + 1) * K * npow th N - (1 + 1) * K * npow th m.
Proof.
  intros Th0 Th1 Hc HNm.
  assert (K0 : 0 <= K).
  { pose proof (Hc 0%nat) as H0. cbn [npow] in H0. rewrite mul1 in H0. exact (le_trans _ _ _ (norm_nonneg _) H0). }
  induction HNm.
  - rewrite vsub_diag, norm_vzero.
    setoid_replace ((1 + 1) * K * npow th N - (1 + 1) * K * npow th N) with (0 : R) by ring.
    apply le_refl.
  - rewrite vsum_S, vsub_vadd_r.
    apply (le_trans _ _ _ (norm_triangle _ _)).
    apply (le_trans _ _ _ (le_le_plus_le _ _ _ _ IHHNm (Hc m))).
    apply le_iff_le0. cbn [npow].
    setoid_replace ((1 + 1) * K * npow th N - (1 + 1) * K * (th * npow th m)
                    - ((1 + 1) * K * npow th N - (1 + 1) * K * npow th m + K * npow th m))
      with (K * npow th m * (1 - (1 + 1) * th)) by ring.
    apply mul_pos_pos; [apply mul_pos_pos; [exact K0|apply npow_pos, Th0]|].
    apply le_iff_le0 in Th1. exact Th1.
Qed.

(* geometric decay of the terms: if |a_n| <= K th^n with 2 th <= 1 and the series converges
   to v, then v is within 2 K th^N of the partial sum of the first N terms *)
Theorem series_geometric_tail (a : nat -> E) v (K th : R) N :
  0 <= th -> (1 + 1) * th <= 1 -> (forall n, `|a n| <= K * npow th n) -> vconverges_to (vsum a) v ->
  `|vsub v (vsum a N)| <= (1 + 1) * K * npow th N.
Proof.
  intros Th0 Th1 Hc Hv.
  assert (K0 : 0 <= K).
  { pose proof (Hc 0%nat) as H0. cbn [npow] in H0. rewrite mul1 in H0. exact (le_trans _ _ _ (norm_nonneg _) H0). }
  pose proof (fun m => geometric_partial_diff a K th N m Th0 Th1 Hc) as Tail.
  apply le_closed. intros eps He. destruct (Hv eps He) as [N0 HN].
  set (m := (N + N0)%nat). specialize (HN m ltac:(unfold m; lia)).
  apply (le_trans _ _ _ (norm_vsub_triangle _ (vsum a m) _)). rewrite addC. apply le_le_plus_le; [|exact HN].
  apply (le_trans _ _ _ (Tail m ltac:(unfold m; lia))).
  apply le_iff_le0.
  setoid_replace ((1 + 1) * K * npow th N - ((1 + 1) * K * npow th N - (1 + 1) * K * npow th m))
    with ((1 + 1) * K * npow th m) by ring.
  apply mul_pos_pos; [apply mul_pos_pos; [apply (le_trans _ 1); [apply le_0_1|];
    setoid_replace (1 : R) with (1 + 0 : R) at 1 by ring; apply le_le_plus_le; [apply le_refl|apply le_0_1]|exact K0]|].
  apply npow_pos, Th0.
Qed.
End GeometricTail.

(* The series of a Taylor homomorphism at a time t.
   The time t is an element of a normed algebra K over which the normed algebra E is a
   module with k (x y) = (k x) y (AlgebraModule), e.g. K = R by scalar multiplication or
   K = E by multiplication.
   For a univariate Hurwitz series f over E, tterm f t n = t^n f_n / n! are the terms of
   f at t.  Sums of Hurwitz series give sums of terms, and the Hurwitz
   product gives the Cauchy product of the terms (the Leibniz rule).  Hence for every
   semiring homomorphism tau : P -> H[nat, E], such as the Taylor map of a derivation,
   the relation  taylor_conv tau t g v  (the terms of tau(g) at t form a geometric series
   with limit v) is closed under sums and products. *)

Section TaylorSeries.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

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

Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Add Ring ERing : (ComSemiRingTheory (A := E)).
Context {K : Type} `{K_alg : NormedAlgebra (CR := CR) K} `{K_act : !NormedModule (CR := CR) K E}
  `{!AlgebraModule K E}.

(* the terms t^n f_n / n! of a univariate series f at t *)
Definition tterm (f : H[nat, E]) (t : K) n : E := vscale ![n] (act_pow t n (f n)).

Lemma sum_vsum (f : nat -> E) N : sum f N == vsum f N.
Proof.
  induction N as [|N IH]; [apply alg_zero|]. rewrite sum_S, vsum_S, IH, alg_add. reflexivity.
Qed.

Lemma tterm_proper (f g : H[nat, E]) t n : f == g -> tterm f t n == tterm g t n.
Proof. intros Hfg. unfold tterm. rewrite (Hfg n). reflexivity. Qed.

Lemma tterm_proper_t (c : H[nat, E]) (t t' : K) n : t == t' -> tterm c t n == tterm c t' n.
Proof. intros Et. unfold tterm. rewrite (act_pow_proper_k _ _ n _ Et). reflexivity. Qed.

Lemma tterm_add (f g : H[nat, E]) (t : K) n : tterm (f + g) t n == vadd (tterm f t n) (tterm g t n).
Proof.
  unfold tterm. change ((f + g) n) with (f n + g n). rewrite alg_add, act_pow_vadd, vscale_addr. reflexivity.
Qed.

Lemma tterm_const (e : E) (t : K) n :
  tterm (fun m => match m with O => e | S _ => 0 end) t n == match n with O => e | S _ => vzero end.
Proof.
  unfold tterm. destruct n.
  - cbn [act_pow]. change (![0]) with (1 : R). apply vscale1.
  - rewrite alg_zero, act_pow_vzero. apply vscale_vzero.
Qed.

(* |t^n f_n / n!| <= |t|^n |f_n| / n! *)
Lemma tterm_norm (f : H[nat, E]) (t : K) n : `|tterm f t n| <= npow (`|t|) n * ![n] * `|f n|.
Proof.
  unfold tterm. rewrite norm_scale, (abs_pos ![n]) by apply invfact_pos.
  setoid_replace (npow (`|t|) n * ![n] * `|f n|) with (![n] * (npow (`|t|) n * `|f n|)) by ring.
  apply mul_le_compat_pos; [apply invfact_pos|]. apply act_pow_bound; [apply norm_nonneg|apply le_refl].
Qed.

(* the Leibniz rule: t^n / n! times the Hurwitz product is the Cauchy product of the terms *)
Lemma tterm_mul (f g : H[nat, E]) (t : K) n :
  tterm (hurwitz_mul f g) t n == cprod (tterm f t) (tterm g t) n.
Proof.
  unfold tterm, cprod, hurwitz_mul. rewrite nat_splits_eq, nat_wsum, sum_vsum, act_pow_vsum, <- vsum_scale.
  apply vsum_ext; intros k Hk.
  rewrite ntimes_vscale, act_pow_vscale, <- vscale_mul.
  assert (Pn : act_pow t n (mul (f k) (g (n - k)%nat))
               == act_pow t (k + (n - k)) (mul (f k) (g (n - k)%nat)))
    by (replace (k + (n - k))%nat with n by lia; reflexivity).
  rewrite Pn, act_pow_mul2, alg_scale_mul, mul_vscale_r, <- vscale_mul.
  apply vscale_proper; [|reflexivity].
  exact (invfact_binomial n k ltac:(lia)).
Qed.

(* real times: t^n f_n / n! by scalar multiplication *)
End TaylorSeries.

Section RealTime.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRingT: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.

Lemma tterm_real (f : H[nat, E]) (t : R) n :
  tterm (K_act := scalar_module) f t n == vscale (npow t n * ![n]) (f n).
Proof. unfold tterm. rewrite act_pow_real, <- vscale_mul. apply vscale_proper; [ring|reflexivity]. Qed.
End RealTime.

Section TaylorConv.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.
Context {Time : Type} `{Time_alg : NormedAlgebra (CR := CR) Time}.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Context `{K_act : !NormedModule (CR := CR) Time E} `{!AlgebraModule Time E}.

(* the terms of tau(g) at t form a geometric series with limit v *)
Section Conv.
Context {P : Type} `{P_semiRing : SemiRing (A := P)}.
Context (tau : P -> H[nat, E]) `{tau_hom : !SemiRingHom tau}.
Variable t : Time.

Definition taylor_conv (g : P) (v : E) := exists K q, geo_series (tterm (tau g) t) K q v.

Lemma taylor_conv_proper g h v w : g == h -> v == w -> taylor_conv g v -> taylor_conv h w.
Proof.
  intros Eg Ev [K [q G]]. exists K, q. refine (geo_ext _ _ _ _ _ _ _ Ev G).
  intros n. apply tterm_proper. apply hom_proper, Eg.
Qed.

Lemma taylor_conv_const g e : (forall n, tau g n == match n with O => e | S _ => 0 end) -> taylor_conv g e.
Proof.
  intros Hg. exists (`|e|), (Qmake 1 2).
  refine (geo_ext _ _ _ _ _ _ _ (reflexivity _) (geo_const e (Qmake 1 2) ltac:(discriminate) ltac:(reflexivity))).
  intros n. rewrite <- (tterm_const e t). symmetry. apply tterm_proper. intros m. apply Hg.
Qed.

(* bring two geometric series to a common ratio *)
Lemma geo_common a b K1 K2 q1 q2 va vb : geo_series a K1 q1 va -> geo_series b K2 q2 vb ->
  geo_series a K1 (Qmax q1 q2) va /\ geo_series b K2 (Qmax q1 q2) vb.
Proof.
  intros G1 G2. pose proof G1 as [_ [A1 _]]. pose proof G2 as [_ [B1 _]].
  assert (M1 : (Qmax q1 q2 < 1)%Q) by (apply Q.max_lub_lt; auto).
  split; [apply (geo_weaken _ _ q1)|apply (geo_weaken _ _ q2)]; auto; [apply Q.le_max_l|apply Q.le_max_r].
Qed.

Lemma taylor_conv_add g h v w : taylor_conv g v -> taylor_conv h w -> taylor_conv (g + h) (vadd v w).
Proof.
  intros [K1 [q1 G1]] [K2 [q2 G2]]. destruct (geo_common _ _ _ _ _ _ _ _ G1 G2) as [G1' G2'].
  eexists; eexists. refine (geo_ext _ _ _ _ _ _ _ (reflexivity _) (geo_add _ _ _ _ _ _ _ G1' G2')).
  intros n. rewrite <- tterm_add. apply tterm_proper. symmetry. apply hom_add.
Qed.

Lemma taylor_conv_mul g h v w : taylor_conv g v -> taylor_conv h w -> taylor_conv (g * h) (mul v w).
Proof.
  intros [K1 [q1 G1]] [K2 [q2 G2]]. destruct (geo_common _ _ _ _ _ _ _ _ G1 G2) as [G1' G2'].
  eexists; eexists. refine (geo_ext _ _ _ _ _ _ _ (reflexivity _) (geo_mul _ _ _ _ _ _ _ G1' G2')).
  intros n. rewrite <- tterm_mul. apply tterm_proper. symmetry. exact (hom_mul g h).
Qed.

Lemma taylor_conv_converges g v : taylor_conv g v -> vconverges_to (vsum (tterm (tau g) t)) v.
Proof. intros [K [q G]]. exact (geo_converges _ _ _ _ G). Qed.
End Conv.
End TaylorConv.
