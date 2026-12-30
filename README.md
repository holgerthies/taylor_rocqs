# Solving analytic initial value problems in Rocq

## Overview
This artifact provides a Rocq/Coq formalization of a constructive Taylor-series solver for multivariate analytic ordinary differential equations, together with small demonstrations and reproducible runs.

## Reference
This artifact accompanies

> Holger Thies.
> *Computing Solutions for Systems of Multivariate Ordinary Differential Equations in Rocq.*
> In Proceedings of the 15th ACM SIGPLAN International Conference on Certified
> Programs and Proofs (CPP 2026), Rennes, France.
> [doi:10.1145/3779031.3779097](https://doi.org/10.1145/3779031.3779097)

The version the paper reports on is tagged `v1.0-cpp`.

## Tested environment
The development has been tested with **Rocq 9.2**.  
It depends only on the Rocq standard library.

Computations inside Rocq use `native_compute`.  For this, Rocq has to be installed together with the
opam package `rocq-native`; otherwise Rocq falls back to `vm_compute`, which gives the same results but is slower.

Small examples can also be evaluated with `compute`.  It needs neither the virtual machine nor a compiler, but is
about ten times slower than `vm_compute`.

## Installing with opam
```bash
opam pin add rocq-taylor-rocqs .
```
This builds the library and installs it under the logical directory `TR`.

## Building the project
From the repository root, generate a Makefile and build:
```bash
rocq makefile -f _CoqProject -o Makefile
make -j
```
`make install` installs the same files as the opam package.

### Running examples

The files in `examples/` illustrate the solver.  They are not part of `make`, and can be
compiled from the repository root or opened interactively, for example

````bash
rocq c -R theories TR examples/real_examples.v
````

The files that draw solutions also need the plugin in `plot/`, see below.

### Faster arithmetic

The solver computes with the integers and rational numbers of the standard library.  `bignums/` contains an
alternative with the machine integers of Rocq.  It needs the opam package `rocq-bignums` and is built, after the library, with

````bash
cd bignums && rocq makefile -f _CoqProject -o Makefile.coq && make -f Makefile.coq
````

A file selects the numbers once at the beginning (add `-R bignums TRBignums` to compile it):

````coq
Require Import fast_arithmetic.
#[local] Existing Instance fast_arithmetic.
````

With `standard_arithmetic` instead, or without such a line, the standard library is used.  All results are the same, but
with `fast_arithmetic` computations inside Rocq are faster, and proofs by computation depend on the
axioms of the machine integers.  Other number types can be used by an instance of the class
`Arithmetic` in `theories/balls/arithmetic.v`.

### Benchmarks

After building the library,

````bash
python3 benchmarks/run.py
````

runs the benchmarks with the extracted solver (see below) and prints the tables of the paper and some more.
Every run is stopped after 20 seconds, so all tables together take a few minutes.  To run also
inside Rocq, with both arithmetics, and to finish the long runs, use the following, which needs `bignums/` (see above) and
takes about six hours:

````bash
python3 benchmarks/run.py --rocq --limit 300
````

A single table is printed by, for example, `python3 benchmarks/run.py blowup`, and `--help` lists
the tables and options.  The results of a complete run are in
[benchmarks/reference/RESULTS.md](benchmarks/reference/RESULTS.md), and as data in `benchmarks/reference/results.csv`.
[benchmarks/SYSTEMS.md](benchmarks/SYSTEMS.md) lists the systems with their equations and sources.

### Examples

`examples/demo.v` shows what the solver can do on a few systems: it defines them, prints and draws the
solutions, computes digits of real numbers and proves them correct, proves that a solution does not blow up before a given time,
and follows solutions in the complex plane.  `examples/pendulum.v` and
`examples/attractor.v` are shorter examples.  The plots in the paper have a file each:
`examples/figure8.v`, `examples/vanderpol.v`, `examples/complex_linear.v`, `examples/lorenz.v`, `examples/cubic.v`
and `examples/tangent.v`.  Runs that take longer than half a minute are commented out there; `benchmarks/figures.v`
writes all plots of the paper to files.  After building the library and the plugin in `plot/` (see below), these files can be
stepped through in Emacs.  `examples/demo.v` also needs `bignums/`.

### Drawing solutions

`plot/` contains a small plugin with a tactic that draws solutions computed by the ball
solver, for real and for complex problems.  It needs a `python3` with `numpy` and
`matplotlib`.  After building the library, build it with

````bash
cd plot && rocq makefile -f _CoqProject -o Makefile.coq && make -f Makefile.coq
````

and then, from the repository root, compile an example with

````bash
OCAMLPATH=$PWD/plot/src rocq c -I plot/src -R theories TR -R plot TRPlot examples/vanderpol.v
````

In a proof, with `D` the data of the problem (`prepare`), `T` the final time, `k` the maximal
number of steps and `wmax` the maximal precision,

````coq
plot (solution D T k wmax).             (* opens a window *)
plot (solution D T k wmax) to "name".   (* writes name.png *)
plot_fast (solution D T k wmax).        (* the same with extracted OCaml code *)
````

`plot_fast` extracts the solver with the given problem to OCaml, compiles it with `ocamlfind` and
`zarith` in a temporary directory, runs it and draws the result.  This takes about two seconds more
than the run, which is a few hundred times faster than in Rocq.

A solution in complex time along paths of line segments is drawn by `paths`, here with precision 40,
order 12 and 2^8 steps for each segment:

````coq
plot (paths cubic_ivp 40 12 8 [upper_path; lower_path]) to "name".
````

The picture shows the components against time, the phase space (real) or the curves in the
complex plane (complex).  The computed points are
rigorous; the curve between them is interpolated.  The script `plot/plot.py` is looked up in the
current directory and the directories above it.  `SetPlotPython "/path/to/python3".` selects
another `python3`.

### The extracted solver

`extraction/` extracts the solver to OCaml, for runs that take too long inside Rocq.  It needs
`zarith`.  After building the library,

````bash
make -C extraction
````

builds `extraction/main`.  A run at a fixed precision, here van der Pol with order 26 and 80 bits
until time 3, every 10th point written, is drawn by the script of the previous section (0 is the exponent j of the step sizes 2^-j h_max):

````bash
extraction/main run vdp 26 80 0 3 10 > vdp.txt
````
````bash
python3 plot/plot.py vdp.txt -o vdp.png
````

`--phase` draws only the phase space, `--steps` the solution, the radii of the balls and the step sizes.  The systems are in `theories/examples/testsystems.v`.  Every step is a
verified step of the solver (`iter_run` in `theories/solver/streaming.v`); one also has to trust the
extraction, `zarith` and `main.ml`, which adds up the times and writes the points.

## Repository contents
- `_CoqProject` — lists the files of the library.
- `rocq-taylor-rocqs.opam` — the opam package description.
- `theories/` — the library; it is installed under the logical directory `TR`.
  - `basics/` — tuples, the algebra classes, constructive reals, rational and real powers.
  - `polynomials/` — polynomials in one and in several variables, and their derivatives.
  - `series/` — multi-indices, Hurwitz series and their composition, formal solutions of ODEs.
  - `analysis/` — normed spaces and algebras, complex numbers, derivatives, power series, solutions of ODEs and gluing.
  - `germs/` — analytic germs and their evaluation, bounds on the formal solution, polynomials as germs, analyticity and uniqueness of the solution.
  - `balls/` — ball arithmetic for real and complex numbers with bounds for the rounding errors, and the reals as sequences of balls.
  - `solver/` — the solver: polynomial IVPs and their coefficients, exact steps and trajectories, steps and runs on balls, correctness, error bounds, reaching a target time, complex time, and the interface for the extraction.
  - `examples/` — the initial value problems of the examples and benchmarks, and lower bounds on blow-up times.
- `examples/` — small examples: real and complex problems, a solution in complex time, integer sequences from formal solutions, and plots.
- `bignums/` — the arithmetic with machine integers (see above).
- `benchmarks/` — the script `run.py`, the files used only for benchmarks and for the figures of the paper, and reference results.
- `plot/` — the tactic `plot` for drawing solutions (see above), with its plugin and Python script.
- `extraction/` — the solver extracted to OCaml.
