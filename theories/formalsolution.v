(*
   Formal solutions of ODEs in differential algebra.
   An ODE  y' = F(y), y(0) = y0  is described algebraically by a
   differential semiring (R, D) (e.g. polynomials, with D p the derivative of
   p(y(t)) along a solution) and a semiring homomorphism eps : R -> K
   (e.g. evaluation at y0).  A formal solution is a homomorphism
   phi : R -> hurwitz nat K into univariate Hurwitz series that commutes
   with the derivatives (D on R, the shift on series) and whose head is eps.
   We show that the Taylor map  p |-> (eps (D^n p))_n  is the unique formal
   solution.  In other words, Hurwitz series over K form the cofree
   differential semiring over K (Keigher).
*)
From Stdlib Require Import Psatz.
From Stdlib Require Import Arith.
From Stdlib Require Import List.
From Stdlib Require Import Setoid.
From Stdlib Require Import Classes.SetoidClass.
Require Import tuple algebra indexset hurwitz polynomial.
Require Export timederiv.
Open Scope algebra_scope.

(* Semiring homomorphisms. *)
Class SemiRingHom {R K : Type} `{SemiRing (A := R)} `{SemiRing (A := K)} (f : R -> K) := {
  hom_proper :: Proper (equiv ==> equiv) f;
  hom_zero : f 0 == 0;
  hom_one : f 1 == 1;
  hom_add : forall a b, f (a + b) == f a + f b;
  hom_mul : forall a b, f (a * b) == f a * f b
}.

(* Univariate Hurwitz series as the model of time series. *)
Section TimeSeries.
Context {K : Type} `{K_semiRing : SemiRing (A := K)}.
Add Ring KRing : (ComSemiRingTheory (A := K)).


(* derivative of a time series: drop the first coefficient *)
Definition hshift (a : H[nat, K]) : H[nat, K] := fun n => a (S n).

(* value at time 0 *)
Definition hhead (a : H[nat, K]) : K := a 0%nat.

Lemma hshift_mul (f g : H[nat, K]) n :
  hurwitz_mul f g (S n)
  == hurwitz_mul (hshift f) g n + hurwitz_mul f (hshift g) n.
Proof.
  unfold hurwitz_mul, hshift; rewrite <- nat_add_unit, splits_add_unit by (cbn; lia).
  rewrite wsum_plus; apply add_proper; apply wsum_ext; intros b c; rewrite nat_add_unit; reflexivity.
Qed.

#[global] Instance hshift_derivation : Derivation hshift.
Proof.
  constructor.
  - intros a b Hab n; apply Hab.
  - intros a b n; reflexivity.
  - intros a b n; apply hshift_mul.
  - intros n; unfold hshift; simpl; destruct (Nat.eq_dec (S n) 0); [lia|reflexivity].
Qed.

#[global] Instance hhead_hom : SemiRingHom hhead.
Proof.
  constructor.
  - intros a b Hab; apply Hab.
  - reflexivity.
  - unfold hhead; simpl; destruct (Nat.eq_dec 0 0); [reflexivity|lia].
  - intros a b; reflexivity.
  - intros a b; unfold hhead; simpl; unfold hurwitz_mul; simpl; ring.
Qed.
End TimeSeries.

Section GeneralLeibniz.
Context {R : Type} `{R_semiRing : SemiRing (A := R)}.
Context (D : R -> R) `{D_derivation : !Derivation D}.

(* D^n (p * q) = sum_k C(n,k) D^k p * D^(n-k) q *)
Lemma general_leibniz n p q :
  Nat.iter n D (p * q)
  == hurwitz_mul (fun k => Nat.iter k D p) (fun k => Nat.iter k D q) n.
Proof.
  revert p q; induction n; intros p q.
  - unfold hurwitz_mul; simpl; rewrite !add0; reflexivity.
  - rewrite Nat.iter_succ_r, derivation_mul, (iter_add D), !IHn, hshift_mul.
    unfold hshift; apply add_proper; unfold hurwitz_mul; apply wsum_ext; intros b c;
      rewrite Nat.iter_succ_r; reflexivity.
Qed.
End GeneralLeibniz.

Section FormalSolution.
Context {R K : Type} `{R_semiRing : SemiRing (A := R)} `{K_semiRing : SemiRing (A := K)}.
Add Ring KRing : (ComSemiRingTheory (A := K)).
Context (D : R -> R) `{D_derivation : !Derivation D}.
Context (eps : R -> K) `{eps_hom : !SemiRingHom eps}.


(* phi is a homomorphism of differential semirings with initial value eps *)
Record formal_solution (phi : R -> H[nat, K]) : Prop := {
  solution_hom : SemiRingHom phi;
  solution_deriv : forall p, phi (D p) == hshift (phi p);
  solution_head : forall p, hhead (phi p) == eps p
}.

(* the Taylor coefficients (with factorials) of the solution *)
Definition taylor_map (p : R) : H[nat, K] := fun n => eps (Nat.iter n D p).

Lemma hom_ntimes k x : eps (ntimes k x) == ntimes k (eps x).
Proof. induction k; simpl; [apply hom_zero | rewrite hom_add, IHk; reflexivity]. Qed.

Lemma hom_wsum {J} (l : list (J * J * nat)) g :
  eps (wsum l g) == wsum l (fun b c => eps (g b c)).
Proof.
  induction l as [|[[b c] k] l IH]; simpl; [apply hom_zero|].
  rewrite hom_add, hom_ntimes, IH; reflexivity.
Qed.

#[global] Instance taylor_map_hom : SemiRingHom taylor_map.
Proof.
  unfold taylor_map; constructor.
  - intros p q Hpq n; rewrite Hpq; reflexivity.
  - intros n; simpl; rewrite (iter_zero D), hom_zero; reflexivity.
  - intros [|n]; simpl.
    + apply hom_one.
    + change (eps (Nat.iter (S n) D 1) == 0).
      rewrite Nat.iter_succ_r, derivation_one, (iter_zero D), hom_zero.
      reflexivity.
  - intros p q n; simpl; rewrite (iter_add D); apply hom_add.
  - intros p q n; simpl; rewrite (general_leibniz D); unfold hurwitz_mul; rewrite hom_wsum.
    apply wsum_ext; intros; apply hom_mul.
Qed.

(* existence *)
Theorem taylor_map_formal_solution : formal_solution taylor_map.
Proof.
  constructor.
  - exact taylor_map_hom.
  - intros p n; unfold taylor_map, hshift; rewrite Nat.iter_succ_r; reflexivity.
  - intros p; reflexivity.
Qed.

(* uniqueness: only the commutation with D and the head are needed *)
Theorem formal_solution_unique phi :
  formal_solution phi -> forall p, phi p == taylor_map p.
Proof.
  intros [_ Hderiv Hhead] p n; revert p; induction n; intros p.
  - apply Hhead.
  - unfold taylor_map; rewrite Nat.iter_succ_r.
    change (phi p (S n)) with (hshift (phi p) n).
    rewrite <- (Hderiv p n); apply IHn.
Qed.
End FormalSolution.

(* The polynomial instance:  y' = F(y), y(0) = y0  with F a polynomial vector field. *)
Section PolynomialODE.
Context {K : Type} `{K_semiRing : SemiRing (A := K)}.
Context {d : nat}.
Abbreviation P := (@mpoly K d).

(* evaluation at the initial value y0 *)
Definition eval_at (y0 : K^d) (p : P) : K := p.[y0].

#[global] Instance eval_at_hom (y0 : K^d) : SemiRingHom (eval_at y0).
Proof.
  unfold eval_at; constructor.
  - apply pmeval_proper.
  - rewrite zero_poly_eval; reflexivity.
  - rewrite <- (const_to_mpoly_eval d 1 y0); apply pmeval_proper.
    symmetry; apply const_to_mpoly_one.
  - intros; apply mpoly_add_spec.
  - intros; apply mpoly_mul_spec.
Qed.

(* the formal solution of the polynomial IVP exists and is unique *)
Theorem polynomial_ode_formal_solution (F : P^d) (y0 : K^d) :
  formal_solution (time_deriv F) (eval_at y0) (taylor_map (time_deriv F) (eval_at y0))
  /\ forall phi, formal_solution (time_deriv F) (eval_at y0) phi ->
           forall p, phi p == taylor_map (time_deriv F) (eval_at y0) p.
Proof.
  split; [apply taylor_map_formal_solution | apply formal_solution_unique].
  all: typeclasses eauto.
Qed.
End PolynomialODE.
