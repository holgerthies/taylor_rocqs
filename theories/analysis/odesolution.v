(* Solutions of ordinary differential equations y' = F(y) for a right-hand side
   F : E -> E, with time in a normed algebra K acting on the normed space E (real time on an
   interval as the main instance), and the polynomial right-hand sides on E^d for a
   normed algebra E used by the solver. *)
From Stdlib Require Import QArith Arith Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass Classes.CRelationClasses.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean tuple polynomial normedspace normedalgebra derivative.

Section ODESolution.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.

(* y solves y' = F(y) on a domain D of a normed algebra K acting on E *)
Definition ode_solution_on {K E} `{NormedAlgebra (CR := CR) K} `{NormedSpace (CR := CR) E} `{!NormedModule K E}
  (D : K -> Prop) (F : E -> E) (y : K -> E) : Type :=
  is_derivative_on D y (fun t => F (y t)).

(* y solves y' = F(y), y(t0) = y0 on D, for a given t0 in D *)
Definition ivp_solution_on {K E} `{NormedAlgebra (CR := CR) K} `{NormedSpace (CR := CR) E} `{!NormedModule K E}
  (D : K -> Prop) (F : E -> E) (t0 : K) (y0 : E) (y : K -> E) : Type :=
  (y t0 == y0) * ode_solution_on D F y.

(* real time: y solves y' = F(y) on [a, b] *)
Definition ode_solution {E} `{NormedSpace (CR := CR) E} (F : E -> E) (a b : R) (y : R -> E) : Type :=
  ode_solution_on (NormedModule0 := scalar_module) (in_interval a b) F y.

(* y solves y' = F(y), y(t0) = y0 on [t0, t1] *)
Definition ivp_solution {E} `{NormedSpace (CR := CR) E} (F : E -> E) (t0 : R) (y0 : E) (t1 : R) (y : R -> E) : Type :=
  ivp_solution_on (NormedModule0 := scalar_module) (in_interval t0 t1) F t0 y0 y.

Lemma solution_restrict {E} `{NormedSpace (CR := CR) E} (F : E -> E) a b a' b' y :
  a <= a' -> b' <= b -> ode_solution F a b y -> ode_solution F a' b' y.
Proof. apply is_derivative_restrict. Qed.

(* a solution stays one for an equal right-hand side, an equal initial value and a
   shorter interval *)
Lemma ivp_solution_change {E} `{NormedSpace (CR := CR) E} (F G : E -> E) t0 y0 y0' t1 t1' y :
  (forall x, F x == G x) -> y0 == y0' -> t1' <= t1 -> ivp_solution F t0 y0 t1 y -> ivp_solution G t0 y0' t1' y.
Proof.
  intros FG Y0 T [I D]. split; [rewrite I; exact Y0|].
  apply (is_derivative_ext y (fun t => F (y t))); [reflexivity|intros; apply FG|].
  apply (is_derivative_restrict _ _ t0 t1); auto. apply le_refl.
Qed.

(* the right-hand side given by polynomials p_0, ..., p_(d-1) over a semiring A *)
Definition poly_field {A} `{SemiRing A} {d} (p : (@mpoly A d)^d) (x : A^d) : A^d := tuple_map (fun q => q.[x]) p.

Lemma poly_field_nth {A} `{SemiRing A} {d} (p : (@mpoly A d)^d) x i : (i < d)%nat ->
  tuple_nth i (poly_field p x) 0 = (tuple_nth i p 0).[x].
Proof. intros Hi. exact (tuple_map_nth (fun q => q.[x]) p i 0 0 Hi). Qed.

Lemma poly_field_proper {A} `{SemiRing A} {d} (p : (@mpoly A d)^d) x y : x == y -> poly_field p x == poly_field p y.
Proof.
  intros Exy. apply (tuple_nth_ext' _ _ 0 0). intros i Hi. rewrite !poly_field_nth by exact Hi.
  apply (pmeval_proper2 (R := A) d (tuple_nth i p 0) (tuple_nth i p 0)); [reflexivity|exact Exy].
Qed.

(* for polynomials over a normed algebra E, the components of a solution on E^(d+1)
   satisfy y_i' = p_i(y), for time in a normed algebra K acting on E *)
Lemma poly_solution_on {K E} `{NormedAlgebra (CR := CR) K} `{NormedAlgebra (CR := CR) E} `{!NormedModule K E}
  {d} (p : (@mpoly E (S d))^(S d)) (D : K -> Prop) y :
  iffT (ode_solution_on D (poly_field p) y)
    (forall i, (i <= d)%nat -> is_derivative_on D (fun t => tuple_nth i (y t) 0) (fun t => (tuple_nth i p 0).[y t])).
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

Lemma poly_solution {E} `{NormedAlgebra (CR := CR) E} {d} (p : (@mpoly E (S d))^(S d)) a b y :
  iffT (ode_solution (poly_field p) a b y)
    (forall i, (i <= d)%nat -> is_derivative (fun t => tuple_nth i (y t) 0) (fun t => (tuple_nth i p 0).[y t]) a b).
Proof. exact (poly_solution_on (NormedModule0 := scalar_module) p (in_interval a b) y). Defined.
End ODESolution.
