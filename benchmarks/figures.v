(* The figures of the paper, written as png files to the current directory.  See plot/plotting.v
   and the README.  Compile from the repository root, after building plot/, with
     OCAMLPATH=$PWD/plot/src rocq c -I plot/src -R theories TR -R plot TRPlot benchmarks/figures.v *)
From Stdlib Require Import ZArith QArith.
Require Import tuple polyivp complex ballreals ballsolver real_solver complexball testsystems plotting complex_solver.

Definition vdp_data := prepare (E := BR) vdp_ivp 100.
Definition clin_data := prepare (E := @cx BRealConstructive) clin_ivp 100.
Definition lorenz3_data := prepare (E := BR) lorenz3_ivp 100.
Definition ric_data := prepare (E := BR) ric_ivp 100.
Definition figure8_data := prepare (E := BR) figure8_ivp 100.

Goal True.
(* computed inside Rocq, with at most 24 bits, until a diameter is larger than 1 *)
plot (solution vdp_data 20 2000 24) to "vdp_balls".
(* the same solver as extracted OCaml code *)
plot_fast (solution vdp_data 30 20000 1000) to "vdp".
plot_fast (solution clin_data 20 20000 1000) to "clin".
(* complex time, computed inside Rocq *)
plot (paths cubic_ivp 40 12 8 (upper_path :: lower_path :: nil)) to "complextime".
(* the blow-up *)
plot_fast (step_sizes (solution ric_data 2 (Z.to_nat 100000) 60)) to "ric".
(* takes about 3 minutes *)
plot_fast (phase (solution lorenz3_data 10 (Z.to_nat 100000) 2000)) to "lorenz".
(* one period; takes about 10 minutes *)
plot_fast (bodies (solution figure8_data (63259#10000) (Z.to_nat 100000) 1000)) to "figure8".
exact I.
Qed.
