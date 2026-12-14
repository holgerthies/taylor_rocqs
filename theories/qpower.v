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
