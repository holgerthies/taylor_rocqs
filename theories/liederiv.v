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
End LieDerivative.
