(* Drawing solutions; see plot/plotting.v and the README.  Compile from the repository root, after
   building plot/, with
     OCAMLPATH=$PWD/plot/src rocq c -I plot/src -R theories TR -R plot TRPlot examples/plot_examples.v *)
From Stdlib Require Import ZArith QArith List.
Require Import tuple polyivp complex ballreals ballsolver real_solver complexball plotting testsystems coefficients complex_solver.
Import ListNotations.
Open Scope poly_scope.

(* van der Pol (mu = 1/2) and Lorenz *)
Definition vdp_data := prepare (E := BR)
  {| ivp_rhs := t(vy; (1#2)%Q * (1%Q - vx * vx) * vy - vx); ivp_y0 := t(0%Q; (1#10)%Q) |} 8.
Definition lorenz_data := prepare (E := BR)
  {| ivp_rhs := t(10%Q * (vy - vx); vx * (28%Q - vz) - vy; vx * vy - (8#3)%Q * vz); ivp_y0 := t(1%Q; 1%Q; 1%Q) |} 6.

(* complex: y' = i y, y(0) = 1, and y1' = i y2, y2' = (i - 1/4) y1, y(0) = (1, i/2) *)
Definition gi : PolyExpr GQ := PConst (mkGQ 0 1).
Definition rot_data := prepare (E := @cx BRealConstructive) {| ivp_rhs := t(gi * vx); ivp_y0 := t(mkGQ 1 0) |} 20.
Definition spiral_data := prepare (E := @cx BRealConstructive)
  {| ivp_rhs := t(gi * vy; PConst (mkGQ (-1#4) 1) * vx); ivp_y0 := t(mkGQ 1 0; mkGQ 0 (1#2)) |} 20.

Goal True.
Time plot (solution rot_data 4 1000 40) to "rot".
(* Time plot (solution spiral_data 4 1000 40) to "spiral". *)
(* Time plot (solution vdp_data 6 2000 32) to "vdp". *)
(* Time plot (solution lorenz_data (1#4) 1000 32) to "lorenz". *)
(* the same with extracted OCaml code, which allows longer runs; needs ocamlfind and zarith *)
Time plot_fast (solution vdp_data 10 2000 100).
Time plot_fast (solution lorenz_data (1#4) 1000 32) to "lorenz_fast".
(* complex time: y' = y^3 along two paths around the singularity at 1/2 *)
Time plot (paths cubic_ivp 40 12 8 [upper_path; lower_path]) to "complextime".
(* in a window: plot (solution rot_data 4 1000 40). *)
exact I.
Qed.
