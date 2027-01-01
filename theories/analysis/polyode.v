(*
   ODEs with a polynomial right-hand side

   Definitions:
     poly_field p == the vector field on E^d given by the polynomials p

   Main results:
     ode_solution_on_components, ode_solution_components : y solves y' = p(y) iff
         y_i' = p_i(y) for every component i
*)
From Stdlib Require Import Classes.CRelationClasses QArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean powers mpolynomial normedspace derivative odesolution.

Section PolynomialODE.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.

Definition poly_field {A} `{SemiRing A} {d} (p : (@mpoly A d)^d) (x : A^d) : A^d := tuple_map (fun q => q.[x]) p.

Lemma poly_field_nth {A} `{SemiRing A} {d} (p : (@mpoly A d)^d) x i : (i < d)%nat ->
  (poly_field p x)\_i = (p\_i).[x].
Proof. intros Hi. exact (tuple_map_nth (fun q => q.[x]) p i 0 0 Hi). Qed.

Lemma poly_field_proper {A} `{SemiRing A} {d} (p : (@mpoly A d)^d) x y : x == y -> poly_field p x == poly_field p y.
Proof.
  intros Exy. apply (tuple_nth_ext' _ _ 0 0). intros i Hi. rewrite !poly_field_nth by exact Hi.
  apply (pmeval_proper2 (R := A) d (tuple_nth i p 0) (tuple_nth i p 0)); [reflexivity|exact Exy].
Qed.

Lemma ode_solution_on_components {K E} `{NormedAlgebra (CR := CR) K} `{NormedAlgebra (CR := CR) E} `{!NormedModule K E}
  {d} (p : (@mpoly E (S d))^(S d)) (D : K -> Prop) y :
  iffT (ode_solution_on D (poly_field p) y)
    (forall i, (i <= d)%nat -> is_derivative_on D (fun t => (y t)\_i) (fun t => (p\_i).[y t])).
Proof.
  unfold ode_solution_on. split; intros Dy.
  - intros i Hi. pose proof (fst (is_derivative_on_components D y (fun t => poly_field p (y t))) Dy i ltac:(lia)) as Di.
    refine (is_derivative_on_ext D _ _ _ _ _ _ Di); intros t _.
    + rewrite (tuple_nth_default (y t) i vzero 0) by lia. reflexivity.
    + rewrite (tuple_nth_default (poly_field p (y t)) i vzero 0), poly_field_nth by lia. reflexivity.
  - apply (snd (is_derivative_on_components D y (fun t => poly_field p (y t)))). intros i Hi.
    refine (is_derivative_on_ext D _ _ _ _ _ _ (Dy i ltac:(lia))); intros t _.
    + rewrite (tuple_nth_default (y t) i vzero 0) by lia. reflexivity.
    + rewrite (tuple_nth_default (poly_field p (y t)) i vzero 0), poly_field_nth by lia. reflexivity.
Defined.

Lemma ode_solution_components {E} `{NormedAlgebra (CR := CR) E} {d} (p : (@mpoly E (S d))^(S d)) a b y :
  iffT (ode_solution (poly_field p) a b y)
    (forall i, (i <= d)%nat -> is_derivative (fun t => (y t)\_i) (fun t => (p\_i).[y t]) a b).
Proof. exact (ode_solution_on_components (NormedModule0 := scalar_module) p (in_interval a b) y). Defined.

End PolynomialODE.
