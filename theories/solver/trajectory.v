(* The solution of one step from (t_k, y_k):  step_solution t_k y_k s = y_k + sol(s - t_k)
   (polystep.v), a function from real time to E^(d+1) for a complete normed algebra E.  It starts at y_k and solves the ODE on
   [t_k - r_k, t_k + r_k],
   r_k = rad p y_k k (polystep.v) for the weight exponent k of the step. *)
From Stdlib Require Import QArith ZArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean tuple polynomial polyivp.
Require Import normedspace normedalgebra derivative odesolution psderivative qpower realpowers seriesproduct intervalproj polystep formalsolution.

Section Trajectory.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

(* a derivative on [-r, r], shifted to [a - r, a + r] *)
Lemma is_derivative_shift {V} `{NormedSpace (CR := CR) V} (g g' : R -> V) a r : is_derivative g g' (- r) r ->
  is_derivative (fun s => g (s - a)) (fun s => g' (s - a)) (a - r) (a + r).
Proof.
  intros D eps He. destruct (D eps He) as [del [Hd ms]]. real_bound ms. exists del. split; [exact Hd|].
  apply deriv_bound_intro. intros x y [X0 X1] [Y0 Y1] Hxy.
  assert (I : forall z, a - r <= z -> z <= a + r -> in_interval (- r) r (z - a)).
  { intros z Z0 Z1. split.
    - setoid_replace (- r) with (a - r - a) by ring. apply le_plus_compat. auto.
    - setoid_replace r with (a + r - a) by ring. apply le_plus_compat. auto. }
  assert (E : y - a - (x - a) == y - x) by ring.
  pose proof (ms (x - a) (y - a) (I x X0 X1) (I y Y0 Y1) ltac:(rewrite E; auto)) as B.
  rewrite E in B. exact B.
Qed.

Lemma opp_le0 r : 0 <= r -> - r <= 0.
Proof.
  intros Hr. setoid_replace (- r) with (0 - r) by ring. setoid_replace (0 : R) with (r - r) at 2 by ring.
  apply le_plus_compat. auto.
Qed.

(* the state space: a complete normed algebra E *)
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Variables (d : nat) (p : (@mpoly E (S d))^(S d)).

(* the solution of the step from (t0, y0) *)
Definition step_solution kw t0 y0 s : E^(S d) := Ysol d p y0 (qpow 2 kw) (s - t0).

Lemma step_solution_start kw t0 y0 : step_solution kw t0 y0 t0 == y0.
Proof.
  unfold step_solution, Ysol. rewrite (sol_proper d p y0 (qpow 2 kw) _ 0) by ring. rewrite sol_zero. change (y0 + 0 == y0). apply add0.
Qed.

Lemma step_solution_ode kw t0 y0 :
  ode_solution (poly_field p) (t0 - rad d p y0 (qpow 2 kw)) (t0 + rad d p y0 (qpow 2 kw)) (step_solution kw t0 y0).
Proof. exact (is_derivative_shift _ _ t0 _ (solution_is_ode d p y0 (qpow 2 kw))). Qed.

Lemma step_solution_deriv kw t0 y0 i : (i <= d)%nat ->
  is_derivative (fun s => tuple_nth i (step_solution kw t0 y0 s) 0) (fun s => (tuple_nth i p 0).[step_solution kw t0 y0 s])
             (t0 - rad d p y0 (qpow 2 kw)) (t0 + rad d p y0 (qpow 2 kw)).
Proof. intros Hi. exact (fst (poly_solution p _ _ _) (step_solution_ode kw t0 y0) i Hi). Qed.

(* on the step itself, [t0, t0 + r] *)
Lemma step_solution_deriv_step kw t0 y0 i : (i <= d)%nat ->
  is_derivative (fun s => tuple_nth i (step_solution kw t0 y0 s) 0) (fun s => (tuple_nth i p 0).[step_solution kw t0 y0 s])
             t0 (t0 + rad d p y0 (qpow 2 kw)).
Proof.
  intros Hi. refine (is_derivative_restrict _ _ _ _ _ _ _ (le_refl _) (step_solution_deriv kw t0 y0 i Hi)).
  setoid_replace (t0 - rad d p y0 (qpow 2 kw)) with (t0 + - rad d p y0 (qpow 2 kw)) by ring. setoid_replace t0 with (t0 + 0) at 2 by ring.
  apply le_le_plus_le; [apply le_refl|]. apply opp_le0, (rad_nonneg d p y0 (qpow 2 kw)).
Qed.

End Trajectory.
