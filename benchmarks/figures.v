(* The figures of the paper, written as png files to the current directory.  See plot/plotting.v
   and the README.  Compile from the repository root, after building plot/, with
     OCAMLPATH=$PWD/plot/src rocq c -I plot/src -R theories TR -R plot TRPlot benchmarks/figures.v
   The Lorenz solution takes about 20 minutes and is computed at a fixed order and precision, in extraction/:
     ./main run butterfly 28 230 4 49/20 20 > lorenz.txt
     python3 ../plot/plot.py lorenz.txt --phase --shift 0,0,27 -o lorenz.png
   The blow-up picture, with the same script:
     ./main run ric 20 60 1 2 > ric.txt
     python3 ../plot/plot.py ric.txt --steps --ymax 30 -o ric.png *)
From Stdlib Require Import ZArith QArith.
Require Import tuple polyivp complex ballreals ballsolver real_solver complexball testsystems plotting complex_solver.

Definition vdp_data := prepare (E := BR) vdp_ivp 20.
Definition clin_data := prepare (E := @cx BRealConstructive) clin_ivp 20.

Goal True.
(* computed inside Rocq, with at most 24 bits, until a diameter is larger than 1 *)
plot (solution vdp_data 20 2000 24) to "vdp_balls".
(* the same solver as extracted OCaml code *)
plot_fast (solution vdp_data 30 20000 1000) to "vdp".
plot_fast (solution clin_data 20 20000 1000) to "clin".
exact I.
Qed.
