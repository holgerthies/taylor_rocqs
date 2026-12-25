(* Powers of rational numbers, and powers and inverses of constructive reals. *)
From Stdlib Require Import ZArith QArith Qpower Qround Psatz Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean.

(* General facts about powers of rational numbers. *)
(* rho'^n <= rho^n for 0 <= rho' <= rho *)
Lemma Qpower_nat_le_compat (r r' : Q) (n : nat) :
  (0 <= r')%Q -> (r' <= r)%Q -> (r' ^ Z.of_nat n <= r ^ Z.of_nat n)%Q.
Proof.
  intros Hr0 Hr; induction n as [|n IH]; [apply Qle_refl|].
  replace (Z.of_nat (S n)) with (Z.of_nat n + 1)%Z by lia.
  rewrite !Qpower_plus' by lia.
  apply Qmult_le_compat_nonneg; split; auto using Qpower_0_le.
Qed.

Lemma Qpower_nat_add (r : Q) n m :
  (r ^ Z.of_nat (n + m) == r ^ Z.of_nat n * r ^ Z.of_nat m)%Q.
Proof.
  destruct (Nat.eq_dec (n + m) 0) as [E|E].
  - assert (n = 0%nat) as -> by lia; assert (m = 0%nat) as -> by lia; reflexivity.
  - rewrite Nat2Z.inj_add; apply Qpower_plus'; lia.
Qed.

Lemma Qpow_S (r : Q) n : (r ^ Z.of_nat (S n) == r * r ^ Z.of_nat n)%Q.
Proof. rewrite Nat2Z.inj_succ, <- Z.add_1_l, Qpower_plus' by lia. simpl; ring. Qed.

Lemma Qpow_nonneg (r : Q) n : (0 <= r)%Q -> (0 <= r ^ Z.of_nat n)%Q.
Proof. intros; apply Qpower_0_le; auto. Qed.

Lemma inject_Z_S n : (inject_Z (Z.of_nat (S n)) == 1 + inject_Z (Z.of_nat n))%Q.
Proof. rewrite Nat2Z.inj_succ, <- Z.add_1_l, inject_Z_plus; reflexivity. Qed.

(* r'^(n+1) + (r - r') (n+1) r'^n <= r^(n+1) *)
Lemma Qpow_diff (r r' : Q) n : (0 <= r')%Q -> (r' <= r)%Q ->
  (r' ^ Z.of_nat (S n) + (r - r') * inject_Z (Z.of_nat (S n)) * r' ^ Z.of_nat n
   <= r ^ Z.of_nat (S n))%Q.
Proof.
  intros Hr0 Hr1; induction n.
  - rewrite !Qpow_S; simpl; unfold inject_Z; simpl; lra.
  - rewrite (Qpow_S r (S n)), (Qpow_S r' (S n)), (inject_Z_S (S n)).
    rewrite (Qpow_S r' n) in *.
    pose proof (Qpow_nonneg r' n Hr0).
    set (p := (r' ^ Z.of_nat n)%Q) in *; set (m := inject_Z (Z.of_nat (S n))) in *.
    set (P := (r ^ Z.of_nat (S n))%Q) in *.
    assert (0 <= m)%Q by (unfold m, QArith_base.Qle; simpl; lia).
    assert (0 <= r)%Q by lra.
    assert ((r * (r' * p + (r - r') * m * p) <= r * P)%Q)
      by (rewrite !(Qmult_comm r); apply Qmult_le_compat_r; auto).
    assert ((0 <= (r - r') * (r - r') * p * m)%Q) by (repeat apply Qmult_le_0_compat; lra).
    nra.
Qed.

(* (r - r') n r'^(n-1) <= r^n *)
Lemma Qpow_diff_pred (r r' : Q) n : (0 <= r')%Q -> (r' <= r)%Q ->
  ((r - r') * inject_Z (Z.of_nat n) * r' ^ Z.of_nat (pred n) <= r ^ Z.of_nat n)%Q.
Proof.
  intros Hr0 Hr1; destruct n as [|n].
  - simpl; unfold inject_Z; simpl; lra.
  - pose proof (Qpow_diff r r' n Hr0 Hr1); pose proof (Qpow_nonneg r' (S n) Hr0); simpl pred; lra.
Qed.

Lemma Qpow_inject_nat a k : ((inject_Z (Z.of_nat a)) ^ Z.of_nat k == inject_Z (Z.of_nat (a ^ k)))%Q.
Proof.
  induction k as [|k IH]; [reflexivity|].
  rewrite Qpow_S, IH, Nat.pow_succ_r', Nat2Z.inj_mul, inject_Z_mult; reflexivity.
Qed.

(* powers with natural exponents by recursion: qpow x n = x^n *)
Fixpoint qpow (x : Q) (n : nat) : Q := match n with O => 1%Q | S n => (x * qpow x n)%Q end.

Lemma qpow_nonneg x n : (0 <= x)%Q -> (0 <= qpow x n)%Q.
Proof. intros. induction n; simpl; [discriminate|]. apply Qmult_le_0_compat; auto. Qed.

Lemma qpow_pos x n : (0 < x)%Q -> (0 < qpow x n)%Q.
Proof. intros. induction n; simpl; [reflexivity|]. apply Qmult_lt_0_compat; auto. Qed.

(* positive rationals, found by instance resolution *)
Class QPos (q : Q) : Prop := qpos : (0 < q)%Q.

#[global] Instance qpow2_pos k : QPos (qpow 2 k).
Proof. apply qpow_pos. reflexivity. Qed.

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

Lemma Qpower_qpow (x : Q) n : (x ^ Z.of_nat n == qpow x n)%Q.
Proof. induction n as [|n IH]; [reflexivity|]. rewrite Qpow_S, IH. reflexivity. Qed.

Lemma qpow_one n : (qpow 1 n == 1)%Q.
Proof. induction n; simpl; [reflexivity|]. rewrite IHn. reflexivity. Qed.

(* Bernoulli's inequality, and the form in which it bounds 1 + x *)
Local Open Scope Q_scope.
Lemma bernoulli x n : 0 <= x -> 1 + inject_Z (Z.of_nat n) * x <= qpow (1 + x) n.
Proof.
  intros X. induction n; [change (1 + 0 * x <= 1); lra|]. change (qpow (1 + x) (S n)) with ((1 + x) * qpow (1 + x) n).
  rewrite Nat2Z.inj_succ, <- Z.add_1_r, inject_Z_plus. assert (0 <= inject_Z (Z.of_nat n)) by (unfold QArith_base.Qle; simpl; lia).
  change (inject_Z 1) with 1. nra.
Qed.

Lemma bernoulli_inv x n : (1 <= n)%nat -> 0 <= x -> x <= inject_Z (Z.of_nat n) ->
  (1 + x) * qpow (1 - x / inject_Z (Z.of_nat n)) n <= 1.
Proof.
  intros N X Xn. set (z := inject_Z (Z.of_nat n)) in *.
  assert (Z1 : 1 <= z) by (unfold z, QArith_base.Qle; simpl; lia).
  set (y := x / z). assert (Ex : Qeq x (z * y)) by (unfold y; field; intros E; rewrite E in Z1; lra).
  assert (0 <= y /\ y <= 1) as [Y0 Y1].
  { split; apply (Qmult_le_l _ _ z); lra || (rewrite <- Ex; lra). }
  pose proof (bernoulli y n Y0) as Bn. fold z in Bn.
  pose proof (qpow_le1 ((1 + y) * (1 - y)) n ltac:(nra) ltac:(nra)) as P1. rewrite qpow_mul in P1.
  pose proof (qpow_nonneg (1 - y) n ltac:(lra)).
  rewrite Ex. nra.
Qed.
Local Close Scope Q_scope.

(* natural numbers as rationals *)
Definition qnat (n : nat) : Q := inject_Z (Z.of_nat n).

Lemma nat_Q_nonneg n : (0 <= inject_Z (Z.of_nat n))%Q.
Proof. unfold QArith_base.Qle. simpl. lia. Qed.

Lemma qnat_S n : Qeq (qnat (S n)) (qnat n + 1).
Proof. unfold qnat. rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite inject_Z_plus. reflexivity. Qed.

Lemma qnat_nonneg n : (0 <= qnat n)%Q.
Proof. unfold qnat, QArith_base.Qle. simpl. lia. Qed.

(* rational powers of 1/2 *)
Fixpoint qhalf n : Q := match n with O => 1%Q | S n => (Qmake 1 2 * qhalf n)%Q end.

Lemma qhalf_nonneg n : (0 <= qhalf n)%Q.
Proof. induction n; simpl; [discriminate|]. apply Qmult_le_0_compat; [discriminate|auto]. Qed.

Lemma qhalf_le n : (qhalf n * (inject_Z (Z.of_nat n) + 1) <= 1)%Q.
Proof.
  induction n; simpl qhalf; [compute; discriminate|].
  rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite inject_Z_plus.
  pose proof (qhalf_nonneg n). pose proof (nat_Q_nonneg n).
  change (inject_Z 1) with 1%Q.
  assert (0 <= qhalf n * inject_Z (Z.of_nat n))%Q by (apply Qmult_le_0_compat; auto). nra.
Qed.

Lemma qhalf_qpow n : (qhalf n == qpow (Qmake 1 2) n)%Q.
Proof. induction n; simpl; [reflexivity|]. rewrite IHn. reflexivity. Qed.

Lemma qhalf_small eps : (0 < eps)%Q -> exists N0, forall n, (N0 <= n)%nat -> (qhalf n <= eps)%Q.
Proof.
  intros He. destruct (Qarchimedean (Qinv eps)) as [p Hp]. exists (Pos.to_nat p). intros n Hn.
  assert (P : (Qmake (Z.pos p) 1 <= inject_Z (Z.of_nat n))%Q).
  { change (inject_Z (Z.pos p) <= inject_Z (Z.of_nat n))%Q. rewrite <- Zle_Qle. rewrite <- positive_nat_Z. lia. }
  assert (E : Qeq (eps * Qinv eps) 1) by (apply Qmult_inv_r; intro; lra).
  pose proof (qhalf_le n). pose proof (qhalf_nonneg n).
  set (ie := Qinv eps) in *. set (h := qhalf n) in *.
  set (m := inject_Z (Z.of_nat n)) in *. set (pp := Qmake (Z.pos p) 1) in *.
  clearbody ie h m pp.
  assert (B1 : (0 <= h * (m + 1 - ie))%Q) by (apply Qmult_le_0_compat; lra).
  assert (B2 : Qeq (h * (eps * ie)) h) by (rewrite E; ring).
  assert (B3 : (0 <= (1 - h * ie) * eps)%Q) by (apply Qmult_le_0_compat; lra).
  lra.
Qed.

(* Facts about powers in the constructive reals: |x^n| = |x|^n, rational powers, and
   powers of 1/2. *)
Require combinatorics.

Lemma two_pow_le n m : (n <= m)%nat -> (Z.pos (two_pow n) <= Z.pos (two_pow m))%Z.
Proof.
  intros Hnm; rewrite !two_pow_Z; apply Z.pow_le_mono_r; lia.
Qed.

(* 2^-p q <= 1 for p = ceil q *)
Lemma two_pow_ceiling q : (QArith_base.Qmult (1 # two_pow (Z.to_nat (Qceiling q))) q <= 1)%Q.
Proof.
  set (p := Z.to_nat (Qceiling q)).
  assert (Hq : (q <= inject_Z (Z.pos (two_pow p)))%Q).
  { apply (Qle_trans _ _ _ (Qle_ceiling q)); rewrite <- Zle_Qle.
    pose proof (two_pow_ge p); unfold p in *; lia. }
  rewrite Qmult_comm; change (q * (1 # two_pow p))%Q with (q / inject_Z (Z.pos (two_pow p)))%Q.
  apply Qle_shift_div_r; [reflexivity|]; rewrite Qmult_1_l; exact Hq.
Qed.

Section RealPowers.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring RPRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Lemma inv2_pos : 0 <= (inv2 : R).
Proof. apply inv_Sn_pos. Qed.

Lemma npow_inject_Qpower (x : Q) n : npow (inject_Q x) n == inject_Q (x ^ Z.of_nat n).
Proof.
  induction n as [|n IH]; [simpl; rewrite Q1; reflexivity|].
  simpl npow; rewrite IH, Qpow_S, archimedean.Qmult; reflexivity.
Qed.

Lemma npow_inject_qpow (x : Q) n : npow (inject_Q x) n == (inject_Q (qpow x n) : R).
Proof. rewrite npow_inject_Qpower. apply injectQ_proper, Qpower_qpow. Qed.

(* 2^-m <= eps for m = denominator of eps *)
Lemma inv2_den_le eps : (0 < eps)%Q -> npow (inv2 : R) (Pos.to_nat (Qden eps)) <= inject_Q eps.
Proof.
  intros Heps; rewrite npow_inv2; apply Qle.
  pose proof (two_pow_ge (Pos.to_nat (Qden eps))) as Ht; rewrite positive_nat_Z in Ht.
  destruct eps as [en ed]; unfold Qlt in Heps; unfold QArith_base.Qle; simpl in *; nia.
Qed.

(* <= is closed: an error 2^-m for every m can be dropped *)
Lemma le_of_inv2 (u v : R) : (forall m, u <= v + npow inv2 m) -> u <= v.
Proof.
  intros Huv; apply le_closed; intros eps Heps.
  apply (le_trans _ _ _ (Huv (Pos.to_nat (Qden eps)))).
  apply le_le_plus_le; [apply le_refl|apply inv2_den_le, Heps].
Qed.

Lemma npow_inv2_anti n m : (n <= m)%nat -> npow (inv2 : R) m <= npow inv2 n.
Proof.
  intros Hnm; rewrite !npow_inv2; apply Qle; unfold QArith_base.Qle; simpl.
  pose proof (two_pow_le n m Hnm); lia.
Qed.

Lemma inv2_ceiling q : npow (inv2 : R) (Z.to_nat (Qceiling q)) * inject_Q q <= 1.
Proof. rewrite npow_inv2, <- Qmult, <- Q1; apply Qle, two_pow_ceiling. Qed.
Lemma factorial_fact n : combinatorics.factorial n == (embNat (fact n) : R).
Proof.
  induction n as [|n IH]; [change (combinatorics.factorial 0) with (1 : R); rewrite embNatQ, <- Q1; reflexivity|].
  change (combinatorics.factorial (S n)) with ((embNat (S n) : R) * combinatorics.factorial n).
  change (fact (S n)) with (S n * fact n)%nat; rewrite IH, combinatorics.nat_mult_compat; reflexivity.
Qed.

Lemma npow_monotone x y n : 0 <= x -> x <= y -> npow x n <= npow (y : R) n.
Proof. intros. induction n; simpl; [apply le_refl|]. apply mul_le_le_compat_pos; auto. apply npow_pos; auto. Qed.

Lemma npow_inv2_qhalf n : npow inv2 n == inject_Q (qhalf n).
Proof.
  induction n; simpl npow; simpl qhalf.
  - rewrite Q1. reflexivity.
  - rewrite IHn, archimedean.Qmult. reflexivity.
Qed.

Lemma two_inv2 : (1 + 1) * inv2 == 1.
Proof.
  pose proof (inv_Sn_spec 1) as E. unfold inv2.
  setoid_replace (1 + 1 : R) with (ntimes 2 1) by (simpl; ring). exact E.
Qed.

Lemma inv2_twice u : inv2 * ((1 + 1) * u) == u.
Proof. setoid_replace (inv2 * ((1 + 1) * u)) with (((1 + 1) * inv2) * u) by ring. rewrite two_inv2. ring. Qed.

End RealPowers.
