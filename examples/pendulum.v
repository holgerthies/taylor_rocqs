(** Pendulum: a non-polynomial system written as a polynomial one **)
From Stdlib Require Import ZArith QArith List.
Require Import tuple polyivp coefficients complex ballreals real_solver complexball existence plotting.
Open Scope Q_scope.
Open Scope poly_scope.

(* limits for the solver *)
Definition max_order := 100%nat.
Definition max_steps := Z.to_nat 10000.
Definition max_bits := 200%Z.

(* a' = v, v' = - sin a, with s = sin a and c = cos a as additional variables *)
Abbreviation v := (PVar 1).
Abbreviation s := (PVar 2).
Abbreviation c := (PVar 3).

Definition pendulum (v0 : Q) := real_pivp t(v; - s; c * v; - (s * v)) t(0; v0; 0; 1).

Goal True.
(* swings back and forth *)
plot_fast (solution (pendulum 1.9) 20 max_order max_steps max_bits).
(* goes over the top *)
plot_fast (solution (pendulum 2.1) 20 max_order max_steps max_bits).
exact I.
Qed.
