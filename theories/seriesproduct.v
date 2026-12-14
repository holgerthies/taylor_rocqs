(* Sums and Cauchy products of series with explicit geometric bounds.
   geo_series a K q v says: |a_n| <= K q^n and |v - sum_(n<M) a_n| <= K q^M / (1 - q)
   for all n, M, with a rational ratio 0 <= q < 1.  Such series converge to v; the
   class is closed under sums (same q) and Cauchy products (with the ratio
   (1 + q) / 2).  All bounds are explicit, so no limits are taken in the proofs. *)
From Stdlib Require Import QArith ZArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean derivative psderivative.

(* rational facts *)
Fixpoint qpow (x : Q) (n : nat) : Q := match n with O => 1%Q | S n => (x * qpow x n)%Q end.
Definition qnat (n : nat) : Q := inject_Z (Z.of_nat n).
Definition cq (q : Q) : Q := Qinv (1 - q).
Definition qmid (q : Q) : Q := ((1 + q) * Qmake 1 2)%Q.
Definition econst (q : Q) : Q := ((1 + q) * cq q)%Q.
Definition dconst (q : Q) : Q := (cq q + econst q)%Q.

Lemma qnat_S n : Qeq (qnat (S n)) (qnat n + 1).
Proof. unfold qnat. rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite inject_Z_plus. reflexivity. Qed.

Lemma qnat_nonneg n : (0 <= qnat n)%Q.
Proof. unfold qnat, QArith_base.Qle. simpl. lia. Qed.

Lemma qpow_nonneg x n : (0 <= x)%Q -> (0 <= qpow x n)%Q.
Proof. intros. induction n; simpl; [discriminate|]. apply Qmult_le_0_compat; auto. Qed.

Lemma qpow_le1 x n : (0 <= x)%Q -> (x <= 1)%Q -> (qpow x n <= 1)%Q.
Proof. intros. induction n; simpl; [discriminate|]. pose proof (qpow_nonneg x n H). nra. Qed.

Lemma qpow_mono x y n : (0 <= x)%Q -> (x <= y)%Q -> (qpow x n <= qpow y n)%Q.
Proof.
  intros. induction n; simpl; [discriminate|].
  pose proof (qpow_nonneg x n H). pose proof (qpow_nonneg y n ltac:(lra)). nra.
Qed.

Lemma qpow_add x n m : Qeq (qpow x (n + m)) (qpow x n * qpow x m).
Proof. induction n; simpl; [ring|]. rewrite IHn. ring. Qed.

Lemma qpow_mul x y n : Qeq (qpow (x * y) n) (qpow x n * qpow y n).
Proof. induction n; simpl; [ring|]. rewrite IHn. ring. Qed.

Lemma qpow_eq x y n : (x == y)%Q -> (qpow x n == qpow y n)%Q.
Proof. intros E. induction n; simpl; [reflexivity|]. apply Qmult_comp; auto. Qed.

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

Definition geo_series (a : nat -> R) (K : R) (q : Q) (v : R) :=
  (0 <= q)%Q /\ (q < 1)%Q /\ 0 <= K /\
  (forall n, abs (a n) <= K * inject_Q (qpow q n)) /\
  (forall M, abs (v - sum a M) <= K * inject_Q (qpow q M * cq q)%Q).

Lemma iq_eq x y : (x == y)%Q -> inject_Q x == inject_Q y.
Proof. intros. apply injectQ_proper. exact H. Qed.

Lemma iq_le x y : (x <= y)%Q -> inject_Q x <= inject_Q y.
Proof. apply archimedean.Qle. Qed.

Lemma scale_le K x y : 0 <= K -> (x <= y)%Q -> K * inject_Q x <= K * inject_Q y.
Proof. intros. apply mul_le_compat_pos; auto. apply iq_le; auto. Qed.

Lemma sum_const (x : R) N : sum (fun _ => x) N == inject_Q (qnat N) * x.
Proof.
  induction N.
  - unfold sum. simpl. unfold qnat. simpl. rewrite Q0. ring.
  - rewrite sum_S, IHN, (iq_eq _ _ (qnat_S N)), archimedean.Qplus, Q1. ring.
Qed.

Lemma geo_ext a b K q v w : (forall n, a n == b n) -> v == w -> geo_series a K q v -> geo_series b K q w.
Proof.
  intros E Ev [Q0 [Q1' [K0 [C T]]]]. repeat split; auto.
  - intros n. rewrite <- E. apply C.
  - intros M. rewrite <- Ev, <- (sum_ext a b M) by (intros; apply E). apply T.
Qed.

Lemma geo_weaken a K q q' v : (q <= q')%Q -> (q' < 1)%Q -> geo_series a K q v -> geo_series a K q' v.
Proof.
  intros L L1 [Q0 [Q1' [K0 [C T]]]]. repeat split; auto; [lra| |].
  - intros n. apply (le_trans _ _ _ (C n)). apply scale_le; auto. apply qpow_mono; auto.
  - intros M. apply (le_trans _ _ _ (T M)). apply scale_le; auto.
    pose proof (qpow_mono q q' M Q0 L). pose proof (cq_mono q q' Q0 L L1).
    pose proof (qpow_nonneg q M Q0). destruct (cq_spec q Q1') as [_ P].
    apply Qmult_le_compat_nonneg; lra.
Qed.

Lemma geo_converges a K q v : geo_series a K q v -> converges_to (sum a) v.
Proof.
  intros [Q0 [Q1' [K0 [C T]]]] eps He.
  destruct (geo_small (qupper K) q eps (nat_Q_nonneg _) Q0 Q1' He) as [N HN].
  exists N. intros M HM. apply (le_trans _ _ _ (T M)).
  apply (le_trans _ (inject_Q (qupper K) * inject_Q (qpow q M * cq q)%Q)).
  - rewrite (mulC K), (mulC (inject_Q (qupper K))). apply mul_le_compat_pos; [|apply qupper_spec].
    apply inject_Q_nonneg'. pose proof (qpow_nonneg q M Q0). destruct (cq_spec q Q1') as [_ P].
    apply Qmult_le_0_compat; lra.
  - rewrite <- archimedean.Qmult. apply iq_le. apply HN. auto.
Qed.

Lemma geo_const c q : (0 <= q)%Q -> (q < 1)%Q ->
  geo_series (fun n => match n with O => c | S _ => 0 end) (abs c) q c.
Proof.
  intros Q0 Q1'. pose proof (cq_ge1 q Q0 Q1'). repeat split; auto; [apply abs_nonneg| |].
  - intros [|n].
    + simpl. rewrite Q1, mul1. apply le_refl.
    + rewrite (proj2 (abs_zero 0)) by reflexivity. apply mul_pos_pos; [apply abs_nonneg|].
      apply inject_Q_nonneg', qpow_nonneg; auto.
  - intros [|M].
    + unfold sum. simpl. setoid_replace (c - 0) with c by ring.
      setoid_replace (abs c) with (abs c * 1) at 1 by ring. rewrite <- Q1.
      apply scale_le; [apply abs_nonneg|]. lra.
    + rewrite sum_S_fun. rewrite (sum_zero (fun n => match S n with O => c | S _ => 0 end)) by (intros; reflexivity).
      setoid_replace (c - (c + 0)) with (0 : R) by ring.
      rewrite (proj2 (abs_zero 0)) by reflexivity. apply mul_pos_pos; [apply abs_nonneg|].
      apply inject_Q_nonneg'. apply Qmult_le_0_compat; [apply qpow_nonneg; auto|lra].
Qed.

Lemma geo_add a b K1 K2 q va vb : geo_series a K1 q va -> geo_series b K2 q vb ->
  geo_series (fun n => a n + b n) (K1 + K2) q (va + vb).
Proof.
  intros [Q0 [Q1' [K10 [C1 T1]]]] [_ [_ [K20 [C2 T2]]]].
  repeat split; auto.
  - setoid_replace (0 : R) with (0 + 0 : R) by ring. apply le_le_plus_le; auto.
  - intros n. apply (le_trans _ _ _ (abs_triangle _ _)).
    setoid_replace ((K1 + K2) * inject_Q (qpow q n)) with (K1 * inject_Q (qpow q n) + K2 * inject_Q (qpow q n)) by ring.
    apply le_le_plus_le; auto.
  - intros M. rewrite <- sum_plus.
    setoid_replace (va + vb - (sum a M + sum b M)) with ((va - sum a M) + (vb - sum b M)) by ring.
    apply (le_trans _ _ _ (abs_triangle _ _)).
    setoid_replace ((K1 + K2) * inject_Q (qpow q M * cq q)%Q)
      with (K1 * inject_Q (qpow q M * cq q)%Q + K2 * inject_Q (qpow q M * cq q)%Q) by ring.
    apply le_le_plus_le; auto.
Qed.

(* the Cauchy product *)
Definition cprod (a b : nat -> R) n := sum (fun k => a k * b (n - k)%nat) (S n).

Lemma mertens a b M : sum (cprod a b) M == sum (fun k => a k * sum b (M - k)%nat) M.
Proof.
  induction M.
  - unfold sum. reflexivity.
  - rewrite sum_S, IHM. unfold cprod. rewrite (sum_S (fun k => a k * sum b (S M - k)%nat)).
    rewrite (sum_ext (fun k => a k * sum b (S M - k)%nat) (fun k => a k * sum b (M - k)%nat + a k * b (M - k)%nat)).
    2: { intros k Hk. replace (S M - k)%nat with (S (M - k)) by lia. rewrite sum_S. ring. }
    rewrite <- sum_plus. replace (S M - M)%nat with 1%nat by lia.
    rewrite (sum_S (fun k => a k * b (M - k)%nat)). replace (M - M)%nat with 0%nat by lia.
    rewrite sum_1. ring.
Qed.

Lemma geo_mul a b K1 K2 q va vb : geo_series a K1 q va -> geo_series b K2 q vb ->
  geo_series (cprod a b) (K1 * K2 * inject_Q (dconst q)) (qmid q) (va * vb).
Proof.
  intros [Q0 [Q1' [K10 [C1 T1]]]] [_ [_ [K20 [C2 T2]]]].
  destruct (qmid_facts q Q0 Q1') as [M0 [M1 [M2 Ec]]].
  destruct (cq_spec q Q1') as [Ecq Pc]. pose proof (cq_ge1 q Q0 Q1') as Cge.
  assert (E0 : (0 <= econst q)%Q) by (unfold econst; apply Qmult_le_0_compat; lra).
  assert (D0 : (0 <= dconst q)%Q) by (unfold dconst; lra).
  assert (KK : 0 <= K1 * K2) by (apply mul_pos_pos; auto).
  (* |a_k| |x_(m-k)| <= K1 K2 q^m r  when  |x_j| <= K2 q^j r *)
  assert (P : forall (x : nat -> R) (r : Q) k m, (0 <= r)%Q -> (k <= m)%nat ->
                (forall j, abs (x j) <= K2 * inject_Q (qpow q j * r)%Q) ->
                abs (a k * x (m - k)%nat) <= K1 * K2 * inject_Q (qpow q m * r)%Q).
  { intros x r k m R0 Hk Hx. rewrite abs_mult.
    apply (le_trans _ ((K1 * inject_Q (qpow q k)) * (K2 * inject_Q (qpow q (m - k) * r)%Q))).
    - apply mul_le_le_compat_pos; auto; apply abs_nonneg.
    - setoid_replace ((K1 * inject_Q (qpow q k)) * (K2 * inject_Q (qpow q (m - k) * r)%Q))
        with (K1 * K2 * (inject_Q (qpow q k) * inject_Q (qpow q (m - k) * r)%Q)) by ring.
      rewrite <- archimedean.Qmult. apply scale_le; auto.
      rewrite Qmult_assoc, <- qpow_add. replace (k + (m - k))%nat with m by lia. lra. }
  repeat split; try lra.
  - apply mul_pos_pos; auto. apply inject_Q_nonneg'; auto.
  - intros n. unfold cprod. apply (le_trans _ _ _ (abs_sum_le _ _)).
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
    assert (Vb : abs vb <= K2 * inject_Q (qpow q 0 * cq q)%Q).
    { pose proof (T2 0%nat) as T. unfold sum in T. simpl in T.
      setoid_replace (vb - 0) with vb in T by ring. exact T. }
    rewrite mertens.
    setoid_replace (va * vb - sum (fun k => a k * sum b (M - k)%nat) M)
      with (vb * (va - sum a M) + sum (fun k => a k * (vb - sum b (M - k)%nat)) M).
    2: { rewrite (sum_ext (fun k => a k * (vb - sum b (M - k)%nat))
                   (fun k => vb * a k + - (1) * (a k * sum b (M - k)%nat))) by (intros; ring).
         rewrite <- sum_plus, <- !sum_mult. ring. }
    apply (le_trans _ _ _ (abs_triangle _ _)).
    apply (le_trans _ (K1 * K2 * inject_Q (cq q * (qpow q M * cq q))%Q +
                       K1 * K2 * inject_Q (qnat M * (qpow q M * cq q))%Q)).
    { apply le_le_plus_le.
      - rewrite abs_mult.
        apply (le_trans _ ((K2 * inject_Q (qpow q 0 * cq q)%Q) * (K1 * inject_Q (qpow q M * cq q)%Q))).
        + apply mul_le_le_compat_pos; auto; apply abs_nonneg.
        + setoid_replace ((K2 * inject_Q (qpow q 0 * cq q)%Q) * (K1 * inject_Q (qpow q M * cq q)%Q))
            with (K1 * K2 * (inject_Q (qpow q 0 * cq q)%Q * inject_Q (qpow q M * cq q)%Q)) by ring.
          rewrite <- archimedean.Qmult. apply scale_le; auto. simpl qpow. lra.
      - apply (le_trans _ _ _ (abs_sum_le _ _)).
        apply (le_trans _ (sum (fun _ => K1 * K2 * inject_Q (qpow q M * cq q)%Q) M)).
        { apply sum_le. intros k Hk. apply (P (fun j => vb - sum b j) (cq q)); [lra|lia|].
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
(* the formal derivative (ps_deriv) of a Cauchy product satisfies the product rule *)
Lemma ntimes_add n m (x : R) : ntimes (n + m) x == ntimes n x + ntimes m x.
Proof. induction n; simpl; [ring|]. rewrite IHn. ring. Qed.

Lemma cprod_deriv a b n :
  ps_deriv (cprod a b) n == cprod (ps_deriv a) b n + cprod a (ps_deriv b) n.
Proof.
  unfold ps_deriv, cprod.
  (* (n+1) a_k b_(n+1-k) = k a_k b_(n+1-k) + (n+1-k) a_k b_(n+1-k) *)
  assert (E : forall k, (k < S (S n))%nat -> ntimes (S n) (a k * b (S n - k)%nat) ==
             ntimes k (a k * b (S n - k)%nat) + ntimes (S n - k) (a k * b (S n - k)%nat)).
  { intros k Hk. rewrite <- ntimes_add. replace (k + (S n - k))%nat with (S n) by lia. reflexivity. }
  assert (L : forall m N (f : nat -> R), ntimes m (sum f N) == sum (fun k => ntimes m (f k)) N).
  { intros m N f. induction N; [unfold sum; simpl; apply ntimes_zero|].
    rewrite !sum_S, ntimes_plus, IHN. reflexivity. }
  rewrite L, (sum_ext _ _ _ E), <- sum_plus. apply ring_eq_plus_eq.
  - rewrite sum_S_fun. simpl ntimes at 1. rewrite addC, add0.
    apply sum_ext. intros k Hk. simpl Nat.sub. rewrite (mulC (a (S k))), ntimes_mult, mulC. reflexivity.
  - rewrite sum_S. replace (S n - S n)%nat with 0%nat by lia. simpl ntimes at 2.
    setoid_replace (sum (fun k => ntimes (S n - k) (a k * b (S n - k)%nat)) (S n) + 0)
      with (sum (fun k => ntimes (S n - k) (a k * b (S n - k)%nat)) (S n)) by ring.
    apply sum_ext. intros k Hk. replace (S n - k)%nat with (S (n - k)) by lia.
    rewrite ntimes_mult. reflexivity.
Qed.
(* a series with |a_n| <= K q^n that converges to v is a geometric series with limit v
   (the tail bound needs <= to be closed) *)
Section FromLimit.

Lemma sum_split (a : nat -> R) M k : sum a (M + k) == sum a M + sum (fun j => a (M + j)%nat) k.
Proof.
  induction k.
  - rewrite Nat.add_0_r. unfold sum at 3. simpl. ring.
  - rewrite Nat.add_succ_r, !sum_S, IHk. ring.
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
  apply le_le_plus_le; [apply le_refl|]. apply mul_pos_pos; auto. apply inject_Q_nonneg'.
  apply Qmult_le_0_compat; [apply qpow_nonneg; auto|lra].
Qed.

Lemma geo_of_limit a K q v : (0 <= q)%Q -> (q < 1)%Q -> 0 <= K ->
  (forall n, abs (a n) <= K * inject_Q (qpow q n)) -> converges_to (sum a) v -> geo_series a K q v.
Proof.
  intros Q0 Q1' K0 C L. repeat split; auto. intros M. apply le_closed. intros eps He.
  destruct (L eps He) as [N0 HN]. specialize (HN (M + N0)%nat ltac:(lia)).
  rewrite sum_split in HN.
  setoid_replace (v - sum a M) with ((v - (sum a M + sum (fun j => a (M + j)%nat) N0)) + sum (fun j => a (M + j)%nat) N0) by ring.
  apply (le_trans _ _ _ (abs_triangle _ _)). rewrite addC. apply le_le_plus_le; auto.
  apply (le_trans _ _ _ (abs_sum_le _ _)).
  apply (le_trans _ (sum (fun j => K * inject_Q (qpow q (M + j))) N0)); [apply sum_le; intros; apply C|].
  apply geo_sum_le; auto.
Qed.
End FromLimit.
End GeoSeries.
