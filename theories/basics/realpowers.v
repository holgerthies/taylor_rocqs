(* Facts about powers in the constructive reals: |x^n| = |x|^n, rational powers, and
   powers of 1/2. *)
From Stdlib Require Import ZArith QArith Qpower Qround Psatz Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean qpower.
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

Lemma abs_of_npow (x : R) n : abs (npow x n) == npow (abs x) n.
Proof.
  induction n as [|n IH]; simpl; [apply abs_pos, le_0_1|].
  rewrite abs_mult, IH; reflexivity.
Qed.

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

Lemma two_nonneg : 0 <= (embNat 2 : R).
Proof. rewrite combinatorics.ntimes_embed; apply combinatorics.ntimes_nonneg, le_0_1. Qed.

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
