(* The derivative of a power series with coefficients in a normed space E.
   Let K, z, rho >= 0 with 2 rho z <= 1, let |c_n| <= K z^n, and let s, s' be the
   limits of
     sum_n x^n c_n   and   sum_n (n+1) x^n c_(n+1)
   for every x in [a, b], where |x| <= rho.  Then s' is the derivative of s on
   [a, b] (derivative.v).  K, z and rho are elements of R, as in the ODE solver,
   whose radius and bounds are not rationals; for eps the rational delta is
     eps / (U + 1),   U = upper (8 K z^2).
   The proof bounds  y^n - x^n - n x^(n-1) (y - x)  by  E_n |y - x|^2  and shows
   sum_n K z^n E_n <= 8 K z^2.  To pass from partial sums to the limits we need
   that <= is closed (le_closed, archimedean.v).  The real partial sums ps_sum are
   used for the components of solutions. *)
From Stdlib Require Import QArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean normedspace derivative.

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

Lemma nat_Q_nonneg n : (0 <= inject_Z (Z.of_nat n))%Q.
Proof. unfold QArith_base.Qle. simpl. lia. Qed.

Section PowerSeriesDerivative.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Definition ps_sum (c : nat -> R) x N := sum (fun n => c n * npow x n) N.
Definition ps_deriv (c : nat -> R) n := ntimes (S n) (c (S n)).
Definition converges_to (u : nat -> R) (l : R) :=
  forall eps, Qlt 0%Q eps -> exists N0, forall N, (N0 <= N)%nat -> abs (l - u N) <= inject_Q eps.

(* a rational upper bound *)
Definition qupper (x : R) : Q := inject_Z (Z.of_nat (upper x)).

Lemma qupper_spec x : x <= inject_Q (qupper x).
Proof.
  apply (le_trans _ _ _ (upper_spec _)). rewrite ntimes_spec, mul1, embNatQ. apply le_refl.
Qed.

(* dpow n x = n x^(n-1) *)
Fixpoint dpow n x : R := match n with O => 0 | S n => npow x n + x * dpow n x end.

Lemma dpow_S n x : dpow (S n) x == ntimes (S n) 1 * npow x n.
Proof.
  induction n; simpl dpow; simpl ntimes.
  - simpl. ring.
  - rewrite IHn. simpl. ring.
Qed.

Lemma abs_opp x : abs (- x) == abs x.
Proof.
  setoid_replace (- x) with ((- (1)) * x) by ring. rewrite abs_mult, abs_neg; [ring|].
  setoid_replace (- (1)) with (0 + - (1)) by ring. setoid_replace (0 : R) with (1 + - (1)) at 2 by ring.
  apply le_plus_compat. apply le_0_1.
Qed.

Lemma abs_sub_le x y : abs (y - x) <= abs y + abs x.
Proof. rewrite <- (abs_opp x). apply abs_triangle. Qed.

Lemma abs_sum_le (f : nat -> R) N : abs (sum f N) <= sum (fun n => abs (f n)) N.
Proof.
  induction N.
  - unfold sum. simpl. rewrite (proj2 (abs_zero 0)) by reflexivity. apply le_refl.
  - rewrite !sum_S. apply (le_trans _ _ _ (abs_triangle _ _)). apply le_le_plus_le; auto. apply le_refl.
Qed.

(* for |x|, |y| <= rho:  |n x^(n-1)| <= dbound rho n  and
   |y^n - x^n - n x^(n-1) (y - x)| <= ebound rho n * |y - x|^2 *)
Fixpoint dbound (rho : R) n : R :=
  match n with O => 0 | S n => npow rho n + rho * dbound rho n end.
Fixpoint ebound (rho : R) n : R :=
  match n with O => 0 | S n => rho * ebound rho n + dbound rho n end.

Section Bounds.
Variables (rho x y : R).
Hypothesis (Hx : abs x <= rho) (Hy : abs y <= rho).

Lemma pow_bound n : abs (npow x n) <= npow rho n.
Proof.
  induction n; simpl.
  - rewrite abs_pos; [apply le_refl|apply le_0_1].
  - rewrite abs_mult. apply mul_le_le_compat_pos; auto; apply abs_nonneg.
Qed.

Lemma dpow_bound n : abs (dpow n x) <= dbound rho n.
Proof.
  induction n; simpl.
  - rewrite (proj2 (abs_zero 0)) by reflexivity. apply le_refl.
  - apply (le_trans _ _ _ (abs_triangle _ _)). apply le_le_plus_le; [apply pow_bound|].
    rewrite abs_mult. apply mul_le_le_compat_pos; auto; apply abs_nonneg.
Qed.

Lemma err_bound n : abs (npow y n - npow x n - dpow n x * (y - x)) <=
  ebound rho n * (abs (y - x) * abs (y - x)).
Proof.
  induction n.
  - simpl. setoid_replace (1 - 1 - 0 * (y - x)) with (0 : R) by ring.
    rewrite (proj2 (abs_zero 0)) by reflexivity.
    setoid_replace (0 * (abs (y - x) * abs (y - x))) with (0 : R) by ring. apply le_refl.
  - setoid_replace (npow y (S n) - npow x (S n) - dpow (S n) x * (y - x))
      with (y * (npow y n - npow x n - dpow n x * (y - x)) + dpow n x * ((y - x) * (y - x)))
      by (simpl; ring).
    simpl ebound.
    setoid_replace ((rho * ebound rho n + dbound rho n) * (abs (y - x) * abs (y - x)))
      with (rho * (ebound rho n * (abs (y - x) * abs (y - x))) +
            dbound rho n * (abs (y - x) * abs (y - x))) by ring.
    apply (le_trans _ _ _ (abs_triangle _ _)). apply le_le_plus_le.
    + rewrite abs_mult. apply mul_le_le_compat_pos; auto; apply abs_nonneg.
    + rewrite !abs_mult.
      apply mul_le_le_compat_pos; [apply abs_nonneg|apply mul_pos_pos; apply abs_nonneg| |apply le_refl].
      apply dpow_bound.
Qed.
End Bounds.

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

(* power series with coefficients in a normed space E *)
Section VectorSeries.
Context {E : Type} `{NormedSpace (CR := CR) E}.

Definition vps_sum (c : nat -> E) (x : R) N : E := vsum (fun n => vscale (npow x n) (c n)) N.
Definition vps_deriv (c : nat -> E) n : E := vscale (ntimes (S n) 1) (c (S n)).
Definition vconverges_to (u : nat -> E) (l : E) :=
  forall eps, Qlt 0%Q eps -> exists N0, forall N, (N0 <= N)%nat -> `|vsub l (u N)| <= inject_Q eps.

Section Main.
Variables (c : nat -> E) (K z rho : R).
Hypothesis (HK : 0 <= K) (Hz : 0 <= z) (Hr : 0 <= rho) (Hw : (1 + 1) * (rho * z) <= 1).
Hypothesis Hc : forall n, `|c n| <= K * npow z n.

(* the constant of the error bound *)
Definition ps_lip := K * ((1 + 1) * (1 + 1) * (1 + 1) * (z * z)).

(* the error of the partial sums *)
Lemma partial_err x y N : abs x <= rho -> abs y <= rho ->
  `|vsub (vsub (vps_sum c y (S N)) (vps_sum c x (S N))) (vscale (y - x) (vps_sum (vps_deriv c) x N))|
  <= ps_lip * (abs (y - x) * abs (y - x)).
Proof.
  intros Bx By.
  assert (D : vps_sum (vps_deriv c) x N == vsum (fun n => vscale (dpow n x) (c n)) (S N)).
  { unfold vps_sum, vps_deriv. rewrite vsum_S_fun. simpl dpow. rewrite vscale_zero, vadd0_l.
    apply vsum_ext. intros i _. rewrite <- vscale_mul. apply vscale_proper; [|reflexivity].
    change (npow x i + x * dpow i x) with (dpow (S i) x). rewrite dpow_S. ring. }
  rewrite D. unfold vps_sum. rewrite <- vsum_scale, <- !vsum_vsub.
  rewrite (vsum_ext _ (fun n => vscale (npow y n - npow x n - dpow n x * (y - x)) (c n))).
  2: { intros n _. rewrite <- vscale_mul. symmetry. rewrite !vscale_sub_l, (mulC (dpow n x)). reflexivity. }
  apply (le_trans _ _ _ (norm_vsum _ _)).
  apply (le_trans _ (sum (fun n => (abs (y - x) * abs (y - x)) * (K * (ebound rho n * npow z n))) (S N))).
  { apply sum_le. intros. rewrite norm_scale, (mulC (abs _)).
    setoid_replace (abs (y - x) * abs (y - x) * (K * (ebound rho i * npow z i)))
      with ((K * npow z i) * (ebound rho i * (abs (y - x) * abs (y - x)))) by ring.
    apply mul_le_le_compat_pos; [apply norm_nonneg|apply abs_nonneg|apply Hc|].
    apply err_bound; auto. }
  rewrite <- sum_mult, <- sum_mult, (mulC ps_lip).
  apply mul_le_compat_pos; [apply mul_pos_pos; apply abs_nonneg|].
  apply mul_le_compat_pos; auto. apply se_bound; auto.
Qed.

Definition ps_mod (eps : Q) : Q := (eps / (qupper ps_lip + 1))%Q.

Variables (s s' : R -> E) (a b : R).
Hypothesis Hab : forall x, in_interval a b x -> abs x <= rho.
Hypothesis Hs : forall x, in_interval a b x -> vconverges_to (vps_sum c x) (s x).
Hypothesis Hs' : forall x, in_interval a b x -> vconverges_to (vps_sum (vps_deriv c) x) (s' x).

Theorem ps_derivative : is_derivative s s' a b.
Proof.
  pose proof (nat_Q_nonneg (upper ps_lip)) as L0.
  intros eps He. exists (ps_mod eps). split; [apply mod_facts; auto|].
  intros x y Hx Hy Hd.
  set (L := qupper ps_lip) in *. set (r := abs (y - x)).
  assert (Bx := Hab x Hx). assert (By := Hab y Hy).
  destruct (mod_facts eps L He L0) as [_ ML].
  (* L |y - x| <= eps and |y - x| <= 2 upper(rho) *)
  assert (LR : inject_Q L * r <= inject_Q eps).
  { apply (le_trans _ (inject_Q L * inject_Q (ps_mod eps))).
    - apply mul_le_compat_pos; auto. apply inject_Q_nonneg'; auto.
    - rewrite <- archimedean.Qmult. apply archimedean.Qle. exact ML. }
  set (rq := qupper rho).
  assert (R2 : r <= inject_Q (2 * rq)%Q).
  { unfold r. apply (le_trans _ _ _ (abs_sub_le _ _)).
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
  rewrite (vsub_approx (s y) (s x) (s' x) (vps_sum c y (S N)) (vps_sum c x (S N)) (vps_sum (vps_deriv c) x N)).
  apply (le_trans _ (inject_Q t1 + (inject_Q t1 + (inject_Q t3 * r + inject_Q L * (r * r))))).
  { setoid_replace (inject_Q t1 + (inject_Q t1 + (inject_Q t3 * r + inject_Q L * (r * r))))
      with ((inject_Q t1 + inject_Q t1 + inject_Q t3 * r) + inject_Q L * (r * r)) by ring.
    apply (le_trans _ _ _ (norm_triangle _ _)). apply le_le_plus_le.
    - apply (le_trans _ _ _ (norm_vsub_le _ _)). apply le_le_plus_le.
      + apply (le_trans _ _ _ (norm_vsub_le _ _)). apply le_le_plus_le; auto.
      + rewrite norm_scale, mulC. apply mul_le_le_compat_pos; [apply norm_nonneg|apply abs_nonneg|exact HN3|apply le_refl].
    - apply (le_trans _ _ _ PE). rewrite (mulC ps_lip), (mulC (inject_Q L)).
      apply mul_le_compat_pos; [apply mul_pos_pos; apply abs_nonneg|apply qupper_spec]. }
  apply (le_trans _ ((inject_Q t1 + (inject_Q t1 + inject_Q (t3 * (2 * rq))%Q)) + inject_Q eps * r)).
  { setoid_replace (inject_Q t1 + (inject_Q t1 + (inject_Q t3 * r + inject_Q L * (r * r))))
      with ((inject_Q t1 + (inject_Q t1 + inject_Q t3 * r)) + r * (inject_Q L * r)) by ring.
    apply le_le_plus_le.
    - apply le_le_plus_le; [apply le_refl|]. apply le_le_plus_le; [apply le_refl|].
      rewrite archimedean.Qmult. apply mul_le_compat_pos; auto.
      apply inject_Q_nonneg', Qlt_le_weak; auto.
    - rewrite (mulC (inject_Q eps)). apply mul_le_compat_pos; [apply abs_nonneg|exact LR]. }
  rewrite addC. apply le_le_plus_le; [apply le_refl|].
  rewrite <- !archimedean.Qplus. apply archimedean.Qle. exact ST.
Qed.
End Main.
End VectorSeries.
End PowerSeriesDerivative.
