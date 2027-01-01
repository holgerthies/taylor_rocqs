(** Van der Pol oscillator (VDP and VDP3 in the paper) **)
From Stdlib Require Import ZArith QArith.
Require Import tuple polyivp coefficients complex ballreals real_solver complexball existence plotting.
Open Scope Q_scope.
Open Scope poly_scope.

(* limits for the solver *)
Definition max_order := 100%nat.
Definition max_steps := Z.to_nat 20000.
Definition max_bits := 1000%Z.

Abbreviation x := (PVar 0).
Abbreviation y := (PVar 1).

(* x' = y, y' = 1/2 (1 - x^2) y - x *)
Definition vdp := real_pivp t(y; 0.5 * (1 - x^2) * y - x) t(0; 0.1).
(* stiffer: x' = y, y' = 2 (1 - x^2) y - x *)
Definition vdp3 := real_pivp t(y; 2 * (1 - x^2) * y - x) t(1.7; 2.4).

Goal True.
(* inside Rocq with only 24 bits: the balls grow until a diameter is larger than 1 *)
plot (solution vdp 20 max_order max_steps 24).
(* with extracted OCaml code and more bits *)
plot_fast (solution vdp 30 max_order max_steps max_bits).
plot_fast (solution vdp3 10 300 max_steps max_bits).
(* the picture in the paper takes about 2 minutes *)
(* plot_fast (solution vdp3 30 300 max_steps max_bits). *)
exact I.
Qed.
