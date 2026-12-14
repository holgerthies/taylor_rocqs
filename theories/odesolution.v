(* Solutions of ordinary differential equations y' = F(y) for a right-hand side
   F : E -> E on a normed space E, and the polynomial right-hand sides on R^d used by
   the solver. *)
From Stdlib Require Import QArith Arith Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean tuple polynomial normedspace derivative polyderivative.

Section ODESolution.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.

(* y solves y' = F(y) on [a, b] *)
Definition ode_solution {E} `{NormedSpace (CR := CR) E} (F : E -> E) (a b : R) (y : R -> E) : Prop :=
  is_derivative y (fun t => F (y t)) a b.

(* y solves y' = F(y), y(t0) = y0 on [t0, t1] *)
Definition ivp_solution {E} `{NormedSpace (CR := CR) E} (F : E -> E) (t0 : R) (y0 : E) (t1 : R) (y : R -> E) : Prop :=
  y t0 == y0 /\ ode_solution F t0 t1 y.

Lemma solution_restrict {E} `{NormedSpace (CR := CR) E} (F : E -> E) a b a' b' y :
  a <= a' -> b' <= b -> ode_solution F a b y -> ode_solution F a' b' y.
Proof. apply is_derivative_restrict. Qed.

(* a solution stays one for an equal right-hand side, an equal initial value and a
   shorter interval *)
Lemma ivp_solution_change {E} `{NormedSpace (CR := CR) E} (F G : E -> E) t0 y0 y0' t1 t1' y :
  (forall x, F x == G x) -> y0 == y0' -> t1' <= t1 -> ivp_solution F t0 y0 t1 y -> ivp_solution G t0 y0' t1' y.
Proof.
  intros FG Y0 T [I D]. split; [rewrite I; exact Y0|].
  apply (is_derivative_ext _ (fun t => F (y t))); [intros; apply FG|].
  apply (is_derivative_restrict _ _ t0 t1); auto. apply le_refl.
Qed.

(* the right-hand side given by polynomials p_0, ..., p_(d-1) *)
Definition poly_field {d} (p : (@mpoly R d)^d) (x : R^d) : R^d := tuple_map (fun q => q.[x]) p.

Lemma poly_field_nth {d} (p : (@mpoly R d)^d) x i : (i < d)%nat ->
  tuple_nth i (poly_field p x) 0 = (tuple_nth i p 0).[x].
Proof. intros Hi. exact (tuple_map_nth (fun q => q.[x]) p i 0 0 Hi). Qed.

(* for polynomials, the components of a solution satisfy y_i' = p_i(y) *)
Lemma poly_solution {d} (p : (@mpoly R (S d))^(S d)) a b y :
  ode_solution (poly_field p) a b y <->
  forall i, (i <= d)%nat -> is_derivative_real (fun t => tuple_nth i (y t) 0) (fun t => (tuple_nth i p 0).[y t]) a b.
Proof.
  unfold ode_solution. rewrite is_derivative_components. split; intros D i Hi.
  - refine (is_derivative_real_ext _ _ _ _ _ _ (fun t => reflexivity _) _ (D i ltac:(lia))).
    intros t. rewrite poly_field_nth by lia. reflexivity.
  - refine (is_derivative_real_ext _ _ _ _ _ _ (fun t => reflexivity _) _ (D i ltac:(lia))).
    intros t. rewrite poly_field_nth by lia. reflexivity.
Qed.
End ODESolution.
