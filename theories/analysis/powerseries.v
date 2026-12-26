(*
   Power series with values in a normed space

   Definitions:
     vconverges_to s v == the sequence s converges to v
     tterm f t n == t^n f_n / n!, the terms of a univariate Hurwitz series f at t

   Main results:
     ps_derivative : a power series can be differentiated termwise
     series_geometric_tail : the truncation error of a series whose terms decay
         geometrically
     vconverges_unique : limits are unique
*)
From Stdlib Require Import QArith Qminmax ZArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean combinatorics powers multiindex hurwitz formalsolution normedspace derivative.

(** * The derivative of a power series *)
(* For |c_n| <= K z^n and 2 rho z <= 1; the modulus is eps / (U + 1) with U = upper (8 K
   z^2). *)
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

Definition qupper (x : R) : Q := inject_Z (Z.of_nat (upper x)).

Lemma qupper_spec x : x <= inject_Q (qupper x).
Proof.
  apply (le_trans _ _ _ (upper_spec _)). rewrite ntimes_spec, mul1, embNatQ. apply le_refl.
Qed.

Fixpoint dbound (rho : R) n : R :=
  match n with O => 0 | S n => npow rho n + rho * dbound rho n end.
Fixpoint ebound (rho : R) n : R :=
  match n with O => 0 | S n => rho * ebound rho n + dbound rho n end.

Section Sums.
Variables (rho z : R).
Hypothesis (Hr : 0 <= rho) (Hz : 0 <= z) (Hw : (1 + 1) * (rho * z) <= 1).

Lemma w_nonneg : 0 <= rho * z.
Proof. apply mul_pos_pos; auto. Qed.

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

Section VectorSeries.
Context {A E : Type} `{NormedAlgebra (CR := CR) A} `{NormedSpace (CR := CR) E} `{!NormedModule A E}.

Definition vps_sum (c : nat -> E) (x : A) N : E := vsum (fun n => act_pow x n (c n)) N.
Definition vps_deriv (c : nat -> E) n : E := (ntimes (S n) 1 *: c (S n))%V.
Definition vconverges_to (u : nat -> E) (l : E) :=
  forall eps, Qlt 0%Q eps -> exists N0, forall N, (N0 <= N)%nat -> `|l - u N| <= inject_Q eps.

Lemma cancel_mid (p q r w : E) : (p - q - (r - q + w) == p - r - w)%V.
Proof.
  unfold vsub. rewrite !vopp_vadd, vopp_vopp, vaddA, (vaddC (vopp r) q).
  rewrite <- (vaddA (vopp q) (vadd q (vopp r))), <- (vaddA (vopp q) q), (vaddC (vopp q) q), vaddI, vadd0_l.
  symmetry. apply vaddA.
Qed.

Lemma cancel_end (p r t w : E) : (p - r - t + (t - w) == p - r - w)%V.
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

Fixpoint dact n (c : E) : E := match n with O => 0%V | S n => (act_pow x n c + x · dact n c)%V end.

Lemma dact_S n c : dact (S n) c == (ntimes (S n) 1 *: act_pow x n c)%V.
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
  `|act_pow y n c - act_pow x n c - (y - x) · dact n c|
  <= ebound rho n * (`|y - x| * `|y - x|) * `|c|.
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

Definition ps_lip := K * ((1 + 1) * (1 + 1) * (1 + 1) * (z * z)).

Lemma partial_err x y N : `|x| <= rho -> `|y| <= rho ->
  `|vps_sum c y (S N) - vps_sum c x (S N) - (y - x) · vps_sum (vps_deriv c) x N|
  <= ps_lip * (`|y - x| * `|y - x|).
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

Lemma iq_eq `{CR : ConstructiveReals} x y : (x == y)%Q -> equiv (inject_Q x : CRcarrier CR) (inject_Q y).
Proof. intros E. apply injectQ_proper. exact E. Qed.

(** * The tail of a geometric series *)
Section GeometricTail.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring GTRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.
Context {E : Type} `{BanachSpace (CR := CR) E}.

Lemma vconverges_unique (u : nat -> E) v w : vconverges_to u v -> vconverges_to u w -> v == w.
Proof.
  intros Hv Hw. apply vsub_eq. apply le_closed. intros eps He.
  assert (He2 : (0 < eps / 2)%Q) by (apply Qlt_shift_div_l; [reflexivity|rewrite Qmult_0_l; exact He]).
  destruct (Hv _ He2) as [N1 H1]. destruct (Hw _ He2) as [N2 H2].
  specialize (H1 (N1 + N2)%nat ltac:(lia)). specialize (H2 (N1 + N2)%nat ltac:(lia)).
  apply (le_trans _ _ _ (norm_vsub_triangle v (u (N1 + N2)%nat) w)).
  apply (le_trans _ (inject_Q (eps / 2) + inject_Q (eps / 2))).
  { apply le_le_plus_le; [exact H1|rewrite norm_vsub_sym; exact H2]. }
  rewrite <- archimedean.Qplus. setoid_replace (0 + inject_Q eps) with (inject_Q eps : R) by ring.
  apply archimedean.Qle. apply Qle_lteq. right. field.
Qed.

Lemma geometric_partial_diff (a : nat -> E) (K th : R) N m :
  0 <= th -> (1 + 1) * th <= 1 -> (forall n, `|a n| <= K * npow th n) -> (N <= m)%nat ->
  `|vsum a m - vsum a N| <= (1 + 1) * K * npow th N - (1 + 1) * K * npow th m.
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

Theorem series_geometric_tail (a : nat -> E) v (K th : R) N :
  0 <= th -> (1 + 1) * th <= 1 -> (forall n, `|a n| <= K * npow th n) -> vconverges_to (vsum a) v ->
  `|v - vsum a N| <= (1 + 1) * K * npow th N.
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

(** * The series of a Taylor homomorphism *)

Section TaylorSeries.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Add Ring ERing : (ComSemiRingTheory (A := E)).
Context {K : Type} `{K_alg : NormedAlgebra (CR := CR) K} `{K_act : !NormedModule (CR := CR) K E}
  `{!AlgebraModule K E}.

Definition tterm (f : H[nat, E]) (t : K) n : E := (![n] *: act_pow t n (f n))%V.

Lemma tterm_proper (f g : H[nat, E]) t n : f == g -> tterm f t n == tterm g t n.
Proof. intros Hfg. unfold tterm. rewrite (Hfg n). reflexivity. Qed.

Lemma tterm_norm (f : H[nat, E]) (t : K) n : `|tterm f t n| <= npow (`|t|) n * ![n] * `|f n|.
Proof.
  unfold tterm. rewrite norm_scale, (abs_pos ![n]) by apply invfact_pos.
  setoid_replace (npow (`|t|) n * ![n] * `|f n|) with (![n] * (npow (`|t|) n * `|f n|)) by ring.
  apply mul_le_compat_pos; [apply invfact_pos|]. apply act_pow_bound; [apply norm_nonneg|apply le_refl].
Qed.

End TaylorSeries.

Section RealTime.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRingT: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.

Lemma tterm_real (f : H[nat, E]) (t : R) n :
  tterm (K_act := scalar_module) f t n == ((npow t n * ![n]) *: f n)%V.
Proof. unfold tterm. rewrite act_pow_real, <- vscale_mul. apply vscale_proper; [ring|reflexivity]. Qed.
End RealTime.

