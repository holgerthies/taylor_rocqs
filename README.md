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
    coqc -R theories TR examples/cauchyreal_examples.v
    ````

- **Interval backend and demos (legacy, see below):** from `legacy/`, after `make` in the root and in `legacy/`,

    ````bash
    coqc -I src -R ../theories TR -R theories TRLegacy examples/demo_small.v
    coqc -I src -R ../theories TR -R theories TRLegacy examples/interval_examples.v
    ````

Benchmark logs corresponding to these runs are provided in the `benchmarks/`
directory.

### Plotting a trajectory (experimental)

The plugin in `legacy/src/` sends a computed trajectory to one of the Python scripts
in `legacy/plot/`, which draws it while the file is being processed.  This is
experimental: it starts an external process, and it is only useful when Rocq is
run from `legacy/`, since the script is looked up by a relative path.

The scripts need `numpy` and `matplotlib`.  From `legacy/`:

````bash
coqc -I src -R ../theories TR -R theories TRLegacy examples/plot.v
````

By default the plugin runs `python3 plot/iplot3.py`.  Both parts can be changed
from inside a file, which is what to do if `python3` is not on the `PATH` or
the working directory is not `legacy/`:

````coq
SetPythonPath "/path/to/python3".
SetPlotScript "/path/to/iplot3.py".
````

## Repository contents
- `_CoqProject` — lists the core library files (example files are not included here).
- `rocq-taylor-rocqs.opam` — the opam package description.
- `theories/` — the library; it is installed under the logical directory `TR`.
  - `basics/` — tuples, the algebra classes, constructive reals, rational and real powers, finite sums.
  - `formal/` — multi-indices, polynomials, Hurwitz series and their composition, the Lie derivative, formal solutions of IVPs.
  - `analysis/` — normed spaces and algebras, derivatives, series bounds, ODE solutions, uniqueness, gluing of steps.
  - `germs/` — analytic germs, their evaluation, bounds on the formal solution and its analytic correctness.
  - `solver/` — the step of the solver for polynomial IVPs, trajectories and their correctness.
  - `balls/` — ball arithmetic, the reals as sequences of balls, the ball solver and its soundness.
- `examples/cauchyreal_examples.v` — additional runs and timing measures over exact reals.
- `legacy/` — the coq-interval backend, which is not verified (it works over the axiomatic Stdlib reals), with its own `_CoqProject` built on top of `theories/`:
  `theories/` (`interval.v`, `interval_string.v`, `iode.v`), `src/` (the plotting plugin), `plot/` (the Python scripts the plugin drives),
  `examples/` (`demo_small.v`, `demo.v`, `interval_examples.v`, `plot.v`) and `benchmarks/bench_interval.out.txt`.
- `benchmarks/` — raw outputs from executing the examples. The logs correspond to the runs reported in the paper.
