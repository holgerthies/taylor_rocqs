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
The [**coq-interval**](https://coqinterval.gitlabpages.inria.fr/) library is required only for the interval backend in `legacy/`.
All other files depend only on the Rocq standard library.

## Installing with opam
```bash
opam pin add rocq-taylor-rocqs .
```
This builds the library and installs it under the logical directory `TR`,
together with the plotting plugin as the findlib package `plot_plugin`.

## Building the project
From the repository root, generate a Makefile and build:
```bash
rocq makefile -f _CoqProject -generate-meta-for-package plot_plugin -o Makefile
make -j
```
The `-generate-meta-for-package` flag is needed because `_CoqProject` also
builds the plotting plugin; without it `Declare ML Module "plot_plugin.plugin"`
cannot be resolved.

`make install` installs the same files as the opam package.

### Running examples and benchmarks

The following example files illustrate the solver and reproduce the benchmark runs.
They can be compiled directly with `coqc` or opened interactively in your preferred Coq IDE.
They are not part of `make`, because some of them run for a long time and
`examples/plot.v` starts an external program.

**Caution:** Some examples need long running-times. 
You might wish to adjust the parameter settings in the files to reduce runtime if needed.

- **Exact reals (Cauchy reals):**

    ````bash
    coqc -R theories TR examples/ballreal_examples.v
    ````

- **Interval backend and demos (legacy, see below):** from `legacy/`, after `make` in the root and in `legacy/`,

    ````bash
    coqc -I src -R ../theories TR -R theories TRLegacy examples/demo_small.v
    coqc -I src -R ../theories TR -R theories TRLegacy examples/interval_examples.v
    ````

Benchmark logs corresponding to these runs are provided in the `benchmarks/`
directory.

### Drawing solutions

`plot/` contains a small plugin with a tactic that draws solutions computed by the ball
solver, for real and for complex problems.  It needs a `python3` with `numpy` and
`matplotlib`.  After building the library, build it with

````bash
cd plot && rocq makefile -f _CoqProject -o Makefile.coq && make -f Makefile.coq
````

and then, from the repository root, compile the example with

````bash
OCAMLPATH=$PWD/plot/src rocq c -I plot/src -R theories TR -R plot TRPlot examples/plot_examples.v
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
verified step of the solver (`iter_run` in `theories/balls/ballrun.v`); one also has to trust the
extraction, `zarith` and `main.ml`, which adds up the times and writes the points.

`extraction/bench.sh` runs the same problems in Rocq (`vm_compute`) and in OCaml, compares the
results and prints the times.  It takes about a minute and a half.  `extraction/bench_long.sh` times
longer runs in OCaml only.

`make -C extraction exact && extraction/bench_exact.sh` times exact runs over the Cauchy reals
and the ball reals against the ball solver.  It takes about a minute.

The old plugin in `legacy/src/`, which drives the scripts in `legacy/plot/`, works only with
the interval solver in `legacy/` (`plot_trajectory`).

## Repository contents
- `_CoqProject` — lists the core library files (example files are not included here).
- `rocq-taylor-rocqs.opam` — the opam package description.
- `theories/` — the library; it is installed under the logical directory `TR`.
  - `basics/` — tuples, the algebra classes, constructive reals, rational and real powers.
  - `formal/` — multi-indices, polynomials, Hurwitz series and their composition, the Lie derivative, formal solutions of IVPs, relations between instances of the algorithms.
  - `analysis/` — normed spaces and algebras, complex numbers, derivatives, power series, ODE solutions: gluing and uniqueness.
  - `germs/` — analytic germs, their evaluation, bounds on the formal solution and its analytic correctness.
  - `solver/` — the step of the solver for polynomial IVPs, trajectories and their correctness.
  - `balls/` — ball arithmetic, the reals as sequences of balls, the ball solver and its soundness.
  - `examples/testsystems.v` — the initial value problems of the examples and benchmarks.
- `examples/ballreal_examples.v` — additional runs and timing measures over exact reals.
- `examples/complex_time.v` — a solution in complex time, along two paths around a singularity.
- `plot/` — the tactic `plot` for drawing solutions (see above), with its plugin and Python script; `examples/plot_examples.v` uses it.
- `extraction/` — the solver extracted to OCaml, with example systems and a benchmark against Rocq (see above).
- `legacy/` — the coq-interval backend, which is not verified (it works over the axiomatic Stdlib reals), with its own `_CoqProject` built on top of `theories/`:
  `theories/` (`interval.v`, `interval_string.v`, `iode.v`), `src/` (the plotting plugin), `plot/` (the Python scripts the plugin drives),
  `examples/` (`demo_small.v`, `demo.v`, `interval_examples.v`, `plot.v`) and `benchmarks/bench_interval.out.txt`.
- `benchmarks/` — raw outputs from executing the examples. The logs correspond to the runs reported in the paper.
