(* The figures of the paper, written as png files to the current directory.  See plot/plotting.v
   and the README.  Compile from the repository root, after building plot/, with
     OCAMLPATH=$PWD/plot/src rocq c -I plot/src -R theories TR -R plot TRPlot benchmarks/figures.v *)
From Stdlib Require Import ZArith QArith.
Require Import tuple polyivp complex ballreals ballsolver real_solver complexball testsystems plotting complex_solver.

Definition vdp_data := prepare (E := BR) vdp_ivp.
Definition vdp3_data := prepare (E := BR) vdp3_ivp.
Definition clin_data := prepare (E := @cx BRealConstructive) clin_ivp.
Definition cubic_data := prepare (E := @cx BRealConstructive) cubic_ivp.
Definition lorenz_data := prepare (E := BR) lorenz_ivp.
Definition ric_data := prepare (E := BR) ric_ivp.
Definition figure8_data := prepare (E := BR) figure8_ivp.

Goal True.
(* computed inside Rocq, with at most 24 bits, until a diameter is larger than 1 *)
plot (solution vdp_data 20 100 2000 24) to "vdp_balls".
(* the same solver as extracted OCaml code *)
plot_fast (solution vdp_data 30 100 20000 1000) to "vdp".
(* takes about 2 minutes *)
plot_fast (solution vdp3_data 30 300 20000 1000) to "vdp3".
plot_fast (solution clin_data 20 100 20000 1000) to "clin".
(* complex time, computed inside Rocq *)
plot (paths cubic_data 40 12 8 (upper_path :: lower_path :: nil)) to "complextime".
(* the blow-up *)
plot_fast (step_sizes (solution ric_data 2 100 (Z.to_nat 100000) 60)) to "ric".
(* takes about 3 minutes *)
plot_fast (phase (solution lorenz_data 10 100 (Z.to_nat 100000) 2000)) to "lorenz".
(* one period; takes about 10 minutes *)
plot_fast (bodies (solution figure8_data (63259#10000) 100 (Z.to_nat 100000) 1000)) to "figure8".
exact I.
Qed.
