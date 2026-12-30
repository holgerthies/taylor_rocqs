(** A solution in complex time (CUBIC in the paper) **)
From Stdlib Require Import ZArith QArith List.
Require Import tuple polyivp coefficients complex ballreals real_solver complexball existence plotting.
Import ListNotations.
Open Scope Q_scope.
Open Scope poly_scope.

(* GQ: Gaussian rationals a + b i *)
Notation "a +i b" := (mkGQ a b) (at level 50).
Abbreviation x := (PVar 0).

(* the solution 1 / sqrt (1 - 2t) has a singularity at t = 1/2 *)
Definition cubic : APIVP (C := GQ) := {| ivp_rhs := t(x^3); ivp_y0 := t(1 +i 0) |}.

(* two paths from 0 to 1 around it: each is a list of straight moves *)
Definition above := [0.5 +i 0.5; 0.5 +i -0.5].
Definition below := [0.5 +i -0.5; 0.5 +i 0.5].

(* 40 bits, order 12, 2^8 steps per segment *)
Goal True.
plot_fast (paths cubic 40 12 8 [above; below]).
(* the same inside Rocq, as in the paper, takes about 30 seconds *)
(* plot (paths cubic 40 12 8 [above; below]). *)
exact I.
Qed.
