(* The Cauchy reals of the standard library as reals of the development.
   The instances for any R : ConstructiveReals are in archimedean.v; completeness
   (has_limit) is derived there from CR_complete. *)
Require Import algebra archimedean.
From Stdlib Require Import Setoid Classes.SetoidClass QArith Qpower ZArith Psatz.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
From Stdlib.Reals Require Import ConstructiveCauchyReals ConstructiveRcomplete.

Definition q (x : Z) (y : positive) := ({| Qnum := x; Qden := y |}).
Notation RQ := (CRcarrier CRealConstructive).

Lemma two_pow_Qpower n : Qeq (2 ^ Z.of_nat n) (Z.pos (two_pow n) # 1).
Proof.
  induction n; [reflexivity|].
  rewrite Nat2Z.inj_succ, <- Z.add_1_r, Qpower_plus by (intro E; discriminate E).
  rewrite IHn. cbn [two_pow]. unfold Qeq; simpl. rewrite Pos2Z.inj_mul. lia.
Qed.

Lemma inv2_npow_spec n : npow (inv2 : RQ) n == archimedean.inject_Q (2 ^ (- Z.of_nat n)).
Proof.
  rewrite npow_inv2. apply injectQ_proper. rewrite Qpower_opp, two_pow_Qpower. reflexivity.
Qed.
