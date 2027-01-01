(** Lorenz attractor (LORENZ in the paper) **)
From Stdlib Require Import ZArith QArith.
Require Import tuple polyivp coefficients complex ballreals real_solver complexball existence plotting.
Open Scope Q_scope.
Open Scope poly_scope.

(* limits for the solver *)
Definition max_order := 100%nat.
Definition max_steps := Z.to_nat 100000.
Definition max_bits := 2000%Z.

Abbreviation x := (PVar 0).
Abbreviation y := (PVar 1).
Abbreviation z := (PVar 2).

Definition lorenz := real_pivp t(10 * (y - x); x * (28 - z) - y; x * y - (8#3)%Q * z) t(15; 15; 36).

Goal True.
(* phase: only the curve in space, colored by time *)
plot_fast (phase (solution lorenz 4 max_order max_steps max_bits)).
(* the picture in the paper takes about 3 minutes *)
(* plot_fast (phase (solution lorenz 10 max_order max_steps max_bits)). *)
exact I.
Qed.
