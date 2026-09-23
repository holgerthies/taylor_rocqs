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
The [**coq-interval**](https://coqinterval.gitlabpages.inria.fr/) library is required for the interval backend.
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

- **Minimal demo:**

    ````bash
    coqc -I src -R theories TR examples/demo_small.v
    ````

- **Exact reals (Cauchy reals):**

    ````bash
    coqc -I src -R theories TR examples/cauchyreal_examples.v
    ````

- **Interval backend:**

    ````bash
    coqc -I src -R theories TR examples/interval_examples.v
    ````

Benchmark logs corresponding to these runs are provided in the `benchmarks/`
directory.

### Plotting a trajectory (experimental)

The plugin in `src/` sends a computed trajectory to one of the Python scripts
in `plot/`, which draws it while the file is being processed.  This is
experimental: it starts an external process, and it is only useful when Rocq is
run from the repository root, since the script is looked up by a relative path.

The scripts need `numpy` and `matplotlib`.  From the repository root:

````bash
coqc -I src -R theories TR examples/plot.v
````

By default the plugin runs `python3 plot/iplot3.py`.  Both parts can be changed
from inside a file, which is what to do if `python3` is not on the `PATH` or
the working directory is not the repository root:

````coq
SetPythonPath "/path/to/python3".
SetPlotScript "/path/to/iplot3.py".
````

## Repository contents
- `_CoqProject` — lists the core library files (example files are not included here).
- `rocq-taylor-rocqs.opam` — the opam package description.
- `theories/` — the library; it is installed under the logical directory `TR`.
- `src/` — the plotting plugin (`g_plot_plugin.mlg`, `plot_plugin.mlpack`, `META.plot_plugin`).
- `plot/` — the Python scripts the plugin drives.
- `examples/demo_small.v` — a minimal usage example.
- `examples/demo.v` — a longer one, over both backends.
- `examples/cauchyreal_examples.v` — additional runs and timing measures over exact reals.
- `examples/interval_examples.v` — same for the coq-interval backend.
- `examples/plot.v` — a minimal use of the plotting plugin.
- `benchmarks/` — raw outputs from executing the examples. The logs correspond to the runs reported in the paper.
