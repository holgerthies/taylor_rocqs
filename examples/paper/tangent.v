(** Blow-up of the tangent (RIC in the paper) **)
From Stdlib Require Import ZArith QArith.
Require Import tuple polyivp coefficients complex ballreals real_solver complexball existence plotting.
Open Scope Q_scope.
Open Scope poly_scope.

(* limits for the solver *)
Definition max_order := 100%nat.
Definition max_steps := Z.to_nat 100000.
Definition max_bits := 60%Z.

Abbreviation x := (PVar 0).

(* x' = 1 + x^2, with solution tan t, which exists until pi/2 *)
Definition tangent := real_pivp t(1 + x^2) t(0).

Goal True.
(* the solution, the radii of the balls and the step sizes *)
plot_fast (step_sizes (solution tangent 2 max_order max_steps max_bits)).
exact I.
Qed.
