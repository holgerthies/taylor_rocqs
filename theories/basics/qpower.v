(* General facts about powers of rational numbers. *)
From Stdlib Require Import ZArith QArith Qpower Psatz Arith.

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
