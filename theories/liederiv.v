(* The Lie derivative along y' = F(y): for a vector field F over a partial differential
   ring, lie_deriv F p = sum_i F_i * d p / d x_i is a derivation, and so are its iterates
   additive.  For polynomials, (lie_deriv F)^n x_i at y0 is the n-th derivative of the
   solution component y_i at time 0 (odederivative.v). *)
From Stdlib Require Import Psatz Arith List Setoid Classes.SetoidClass.
Require Import tuple algebra polynomial.
Open Scope algebra_scope.

Section DerivationTheory.
Context {R : Type} `{R_semiRing : SemiRing (A := R)}.
Add Ring RRing : (ComSemiRingTheory (A := R)).
Context (D : R -> R) `{D_derivation : !Derivation D}.

Lemma derivation_zero : D 0 == 0.
Proof.
  setoid_replace (0 : R) with (0 * 0 : R) at 1 by ring.
  rewrite derivation_mul; ring.
Qed.

#[global] Instance iter_proper n : Proper (equiv ==> equiv) (Nat.iter n D).
Proof.
  induction n; intros p q Hpq; [exact Hpq|].
  simpl; apply derivation_proper; apply IHn; exact Hpq.
Qed.

Lemma iter_add n p q : Nat.iter n D (p + q) == Nat.iter n D p + Nat.iter n D q.
Proof. induction n; [reflexivity|]; simpl; rewrite IHn; apply derivation_add. Qed.

Lemma iter_zero n : Nat.iter n D 0 == 0.
Proof. induction n; [reflexivity|]; simpl; rewrite IHn; apply derivation_zero. Qed.
End DerivationTheory.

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

(* the Lie derivative of polynomials with only the raw operations, so that the solver can
   compute it on balls; over a semiring it is lie_deriv (poly_lie_deriv_eq) *)
Section RawPolynomialLieDerivative.
Context {K : Type} `{K_rawRing : RawRing (A := K)}.
Context {d : nat}.

Definition poly_lie_deriv (F : (@mpoly K d)^d) (p : @mpoly K d) : @mpoly K d :=
  sum (fun j => tuple_nth j F 0 * poly_pdiff j p) d.
End RawPolynomialLieDerivative.

Section PolynomialLieDerivative.
Context {K : Type} `{K_semiRing : SemiRing (A := K)}.
Context {d : nat}.

Lemma poly_lie_deriv_eq (F : (@mpoly K d)^d) : poly_lie_deriv F = lie_deriv F.
Proof. reflexivity. Qed.

#[global] Instance poly_lie_deriv_derivation (F : (@mpoly K d)^d) : Derivation (lie_deriv F).
Proof. apply lie_deriv_derivation. Qed.
End PolynomialLieDerivative.
