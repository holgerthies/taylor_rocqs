(* The time derivative along y' = F(y): for a vector field F over a partial differential
   ring, time_deriv F p = sum_i F_i * d p / d x_i is a derivation, and so are its iterates
   additive.  For polynomials, (time_deriv F)^n x_i at y0 is the n-th derivative of the
   solution component y_i at time 0 (odederivative.v). *)
From Stdlib Require Import Psatz Arith List Setoid Classes.SetoidClass.
Require Import tuple algebra polynomial.
Open Scope algebra_scope.

(* A derivation on a commutative semiring. *)
Class Derivation {R : Type} `{SemiRing (A := R)} (D : R -> R) := {
  derivation_proper :: Proper (equiv ==> equiv) D;
  derivation_add : forall a b, D (a + b) == D a + D b;
  derivation_mul : forall a b, D (a * b) == D a * b + a * D b;
  derivation_one : D 1 == 0
}.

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

Section TimeDerivative.
Context {P : Type} `{P_pdiff : PartialDifferentialRing (A := P)}.
Add Ring PRing : (ComSemiRingTheory (A := P)).
Context {d : nat}.

Definition time_deriv (F : P^d) (p : P) : P := sum (fun i => F\_i * pdiff i p) d.

Lemma time_deriv_derivation (F : P^d) : (forall i, pdiff i 1 == 0) -> Derivation (time_deriv F).
Proof.
  intros H1; unfold time_deriv; constructor.
  - intros p q Hpq; apply sum_ext; intros i _; rewrite Hpq; reflexivity.
  - intros p q; rewrite sum_plus; apply sum_ext; intros i _.
    rewrite pdiff_plus; ring.
  - intros p q; rewrite (mulC (sum _ d) q), !sum_mult, sum_plus.
    apply sum_ext; intros i _.
    rewrite pdiff_mult; ring.
  - apply sum_zero; intros i _; rewrite H1; apply mul0.
Qed.
End TimeDerivative.

Section PolynomialTimeDerivative.
Context {K : Type} `{K_semiRing : SemiRing (A := K)}.
Context {d : nat}.

#[global] Instance poly_time_deriv_derivation (F : (@mpoly K d)^d) : Derivation (time_deriv F).
Proof. apply time_deriv_derivation; intros i; apply poly_pdiff1. Qed.
End PolynomialTimeDerivative.
