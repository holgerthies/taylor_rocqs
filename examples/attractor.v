(** Roessler attractor **)
From Stdlib Require Import ZArith QArith List.
Require Import tuple polyivp coefficients complex ballreals real_solver complexball existence plotting.
Open Scope Q_scope.
Open Scope poly_scope.

(* limits for the solver *)
Definition max_order := 100%nat.
Definition max_steps := Z.to_nat 20000.
Definition max_bits := 300%Z.

Abbreviation x := (PVar 0).
Abbreviation y := (PVar 1).
Abbreviation z := (PVar 2).

Definition roessler := real_pivp t(- y - z; x + 0.2 * y; 0.2 + z * (x - 5.7)) t(1; 1; 0).

(* takes about 10 seconds *)
Goal True.
plot_fast (solution roessler 20 max_order max_steps max_bits).
exact I.
Qed.
