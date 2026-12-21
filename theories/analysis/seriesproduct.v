(* Sums and Cauchy products of series with explicit geometric bounds, with values in a
   normed space E.  geo_series a K q v says: |a_n| <= K q^n and |v - sum_(n<M) a_n| <= K q^M / (1 - q)
   for all n, M, with a rational ratio 0 <= q < 1.  Such series converge to v; the
   class is closed under sums (same q) and, in a normed algebra, under Cauchy products (with
   the ratio (1 + q) / 2).  All bounds are explicit, so no limits are taken in the proofs. *)
From Stdlib Require Import QArith ZArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean qpower realpowers derivative psderivative normedspace normedalgebra.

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
