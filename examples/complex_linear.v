(** Complex linear system (CLIN in the paper) **)
From Stdlib Require Import ZArith QArith.
Require Import tuple polyivp coefficients complex ballreals real_solver complexball existence plotting.
Open Scope Q_scope.
Open Scope poly_scope.

(* limits for the solver *)
Definition max_order := 100%nat.
Definition max_steps := Z.to_nat 20000.
Definition max_bits := 1000%Z.

(* GQ: Gaussian rationals a + b i *)
Notation "a +i b" := (mkGQ a b) (at level 50).
Abbreviation i := (PConst (0 +i 1)).
Abbreviation x := (PVar 0).
Abbreviation y := (PVar 1).

(* x' = i y, y' = (i - 1/4) x *)
Definition clin := complex_pivp t(i * y; PConst (-0.25 +i 1) * x) t(1 +i 0; 0 +i 0.5).

Goal True.
plot_fast (solution clin 20 max_order max_steps max_bits).
exact I.
Qed.
