# Solving analytic initial value problems in Rocq

## Overview
This artifact provides a Rocq/Coq formalization of a constructive Taylor-series solver for multivariate analytic ordinary differential equations.

## Tested environment
The development has been tested with **Rocq 9.2** and depends only on the Rocq standard library.
All statements in `theories/` are closed under the global context.
The optional faster arithmetic in `bignums/` additionally relies on axioms for Rocq's BigNums.

The following are needed for some of the examples and benchmarks:

- the opam package `rocq-bignums` for faster arithmetic (`bignums/`)
- `python3` with `numpy` and `matplotlib` for plots (`plot/`)
- `ocamlfind` and `zarith` for the extracted solver

## Building the project
From the repository root, generate a Makefile and build:
```bash
rocq makefile -f _CoqProject -o Makefile
make -j
```
The faster arithmetic and the plotting tactics are built separately:
```bash
(cd bignums && rocq makefile -f _CoqProject -o Makefile.coq && make -f Makefile.coq)
(cd plot && rocq makefile -f _CoqProject -o Makefile.coq && make -f Makefile.coq)
```

### Example
The following file defines the Lorenz system by its right-hand side and initial value, computes the solution until time 5 and plots it.
The last three arguments of `solution` are limits for the order, the number of steps and the precision in bits.

```coq
From Stdlib Require Import ZArith QArith.
Require Import tuple polyivp coefficients complex ballreals real_solver complexball existence plotting.
Open Scope Q_scope.
Open Scope poly_scope.

Abbreviation x := (PVar 0).
Abbreviation y := (PVar 1).
Abbreviation z := (PVar 2).

Definition lorenz := real_pivp t(10 * (y - x); x * (28 - z) - y; x * y - (8#3)%Q * z) t(15; 15; 36).

Goal True.
plot_fast (phase (solution lorenz 5 100 5000 500)).
exact I.
Qed.
```

This takes about 20 seconds and shows the picture in a window.

<img src="images/lorenz.png" alt="Lorenz attractor" width="600">

See also [examples/demo.v](examples/demo.v) for how to use the solver, and the folder [examples](examples) for more examples.

### Running examples and benchmarks

- **Demo:**

    ````bash
    OCAMLPATH=$PWD/plot/src rocq c -I plot/src -R theories TR -R plot TRPlot -R bignums TRBignums examples/demo.v
    ````

- **To run the Benchmarks for the extracted solver:**

    ````bash
    python3 benchmarks/run.py
    ````

- **To run all Benchmarks including those inside Rocq** (**Note:** this takes several hours):

    ````bash
    python3 benchmarks/run.py --rocq --limit 300
    ````

## Repository contents
- `theories/` — the library.
- `examples/demo.v` — usage examples.
- `examples/paper/` — the plots of the paper.
- `examples/` — some further examples.
- `benchmarks/` — the benchmark script, the [systems](benchmarks/SYSTEMS.md) and the [results](benchmarks/reference/RESULTS.md).
- `bignums/` — faster arithmetic with machine integers.
- `plot/` — the plotting tactics.
- `extraction/` — the solver extracted to OCaml.

## Reference
> Holger Thies.
> *Computing Solutions for Systems of Multivariate Ordinary Differential Equations in Rocq.*
> In Proceedings of the 15th ACM SIGPLAN International Conference on Certified
> Programs and Proofs (CPP 2026), Rennes, France.
> [doi:10.1145/3779031.3779097](https://doi.org/10.1145/3779031.3779097)

The version the paper reports on is tagged `v1.0-cpp`.
