(* The Lie derivative along y' = F(y): for a vector field F over a partial differential
   semiring, lie_deriv F p = sum_i F_i * pdiff i p is a derivation.  The polynomial
   instance is in polyivp.v. *)
From Stdlib Require Import Psatz Arith List Setoid Classes.SetoidClass.
Require Import tuple algebra.
Open Scope algebra_scope.

Section LieDerivative.
Context {P : Type} `{P_pdiff : PartialDifferentialRing (A := P)}.
Add Ring PRing : (ComSemiRingTheory (A := P)).
Context {d : nat}.

Definition lie_deriv (F : P^d) (p : P) : P := sum (fun i => F\_i * pdiff i p) d.

Lemma lie_deriv_derivation (F : P^d) : Derivation (lie_deriv F).
Proof.
  unfold lie_deriv; constructor.
  - intros p q Hpq; apply sum_ext; intros i _; rewrite Hpq; reflexivity.
  - intros p q; rewrite sum_plus; apply sum_ext; intros i _.
    rewrite pdiff_plus; ring.
  - intros p q; rewrite (mulC (sum _ d) q), !sum_mult, sum_plus.
    apply sum_ext; intros i _.
    rewrite pdiff_mult; ring.
  - apply sum_zero; intros i _; rewrite pdiff_one; apply mul0.
Qed.

(* the Lie derivative of the i-th variable v, i.e. pdiff i v = 1 and pdiff j v = 0 for
   j <> i, is the i-th component of F *)
Lemma lie_deriv_variable (F : P^d) v i : (i < d)%nat -> pdiff i v == 1 ->
  (forall j, (j < d)%nat -> j <> i -> pdiff j v == 0) -> lie_deriv F v == F\_i.
Proof.
  intros Hi H1 H0. unfold lie_deriv. rewrite (sum_single _ i); auto.
  - rewrite H1; ring.
  - intros j Hj N. rewrite H0; auto; ring.
Qed.
End LieDerivative.
