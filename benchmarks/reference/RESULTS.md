# Benchmark results

Written by [run.py](../run.py), together with the same data in [results.csv](results.csv).
Measured on Apple M1 Max, Rocq 9.2, OCaml 4.14.4.

The systems are defined in [testsystems.v](../../theories/examples/testsystems.v), and
listed with their sources in [SYSTEMS.md](../SYSTEMS.md).  The rows are sorted by the problem.

- **Attempts**: the number of attempts, each with a higher precision than the one before
- **w**, **N**: the working precision in bits and the Taylor order in the last attempt, at most wmax and Nmax
- **Radius**: the solver encloses each component of the solution in an interval; this is half the width of the
  widest of these intervals at the end, so a bound on the error of all components at the final time
- **Rocq Stdlib (s)**, **Rocq Bignums (s)**: the time in seconds inside Rocq with `native_compute`, with the integers
  and rational numbers of the standard library (`standard_arithmetic`) and with those of the Bignums library,
  which use machine integers (`fast_arithmetic`); loading the libraries is not included
- **OCaml (s)**: the time of the extracted program, which uses the integers of `zarith`
- An empty entry was not run, inside Rocq because it was expected to take more than 300 seconds; >300 means that the run was stopped after 300 seconds.

## Trajectories for growing times

How the precision, the number of steps and the time grow with T. All runs have Nmax = 100 and wmax = 1000.

| Problem | Name | T | Attempts | w | N | Steps | Radius | Rocq Stdlib (s) | Rocq Bignums (s) | OCaml (s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Exponential function | EXP | 1 | 1 | 30 | 12 | 64 | 3.7e-07 | 0.60 | 0.42 | 0.00031 |
| Exponential function | EXP | 10 | 1 | 30 | 12 | 640 | 5.6e-03 | 1.4 | 0.51 | 0.0030 |
| Exponential function | EXP | 50 | 4 | 100 | 40 | 3200 | 2.5e-06 | >300 | 6.3 | 0.17 |
| Exponential function | EXP | 100 | 6 | 225 | 90 | 6400 | 3.0e-21 |  | 86.8 | 2.1 |
| Lorenz system | LORENZ | 1/2 | 1 | 30 | 12 | 352 | 9.0e-02 | 3.3 | 0.84 | 0.016 |
| Lorenz system | LORENZ | 1 | 3 | 67 | 27 | 976 | 2.9e-06 | 160.7 | 3.9 | 0.36 |
| Lorenz system | LORENZ | 2 | 4 | 100 | 40 | 1774 | 1.0e-06 | >300 | 15.2 | 1.4 |
| Lorenz system | LORENZ | 3 | 5 | 150 | 60 | 2612 | 8.3e-11 |  | 60.5 | 4.7 |
| Lorenz system | LORENZ1 | 1/2 | 1 | 30 | 12 | 695 | 6.2e-02 | 5.4 | 0.88 | 0.045 |
| Lorenz system | LORENZ1 | 1 | 2 | 45 | 18 | 1207 | 1.9e-02 | 40.5 | 2.3 | 0.17 |
| Lorenz system | LORENZ1 | 2 | 3 | 67 | 27 | 2231 | 3.0e-01 | >300 | 7.3 | 0.76 |
| Lorenz system | LORENZ1 | 3 | 4 | 100 | 40 | 3255 | 2.7e-02 |  | 24.8 | 2.5 |
| Three bodies, figure eight | FIGURE8 | 1/10 | 1 | 30 | 12 | 103 | 2.6e-06 | 6.9 | 1.3 | 0.11 |
| Three bodies, figure eight | FIGURE8 | 1/2 | 1 | 30 | 12 | 1911 | 8.1e-05 | 135.4 | 13.1 | 1.8 |
| Three bodies, figure eight | FIGURE8 | 1 | 1 | 30 | 12 | 4218 | 1.5e-03 | >300 | 28.3 | 4.2 |
| Three bodies, figure eight | FIGURE8 | 2 | 1 | 30 | 12 | 8745 | 4.0e-01 | >300 | 65.4 | 11.2 |
| Van der Pol oscillator | VDP | 1 | 1 | 30 | 12 | 64 | 4.7e-07 | 0.66 | 0.44 | 0.0014 |
| Van der Pol oscillator | VDP | 10 | 1 | 30 | 12 | 640 | 7.2e-02 | 2.1 | 0.64 | 0.010 |
| Van der Pol oscillator | VDP | 20 | 3 | 67 | 27 | 1861 | 1.1e-05 | 126.2 | 4.3 | 0.39 |
| Van der Pol oscillator | VDP | 40 | 5 | 150 | 60 | 5003 | 8.5e-13 | >300 | 73.6 | 6.8 |
| Van der Pol oscillator | VDP3 | 1 | 1 | 30 | 12 | 743 | 1.2e-03 | 3.4 | 0.76 | 0.020 |
| Van der Pol oscillator | VDP3 | 5 | 3 | 67 | 27 | 2664 | 1.0e-05 | 257.7 | 7.7 | 0.73 |
| Van der Pol oscillator | VDP3 | 10 | 4 | 100 | 40 | 4821 | 1.5e-04 | >300 | 27.9 | 3.3 |
| Van der Pol oscillator | VDP3 | 20 | 6 | 225 | 90 | 9839 | 8.0e-16 |  | >300 | 37.2 |
| Van der Pol oscillator | VDP10 | 1/2 | 2 | 45 | 18 | 1025 | 2.0e-05 | 22.7 | 1.9 | 0.099 |
| Van der Pol oscillator | VDP10 | 1 | 3 | 67 | 27 | 2049 | 6.3e-06 | 214.0 | 5.7 | 0.53 |
| Van der Pol oscillator | VDP10 | 2 | 4 | 100 | 40 | 4097 | 1.7e-04 |  | 23.0 | 2.4 |
| Van der Pol oscillator | VDP10 | 5 | 6 | 225 | 90 | 9596 | 1.8e-15 |  | >300 | 31.7 |

## Runs until a time T

The solver searches for the parameters until it reaches T. All runs have Nmax = 100 and wmax = 1000.

| Problem | Name | T | Attempts | w | N | Steps | Radius | Rocq Stdlib (s) | Rocq Bignums (s) | OCaml (s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Bessel equation | E1 | 20 | 2 | 45 | 18 | 1329 | 1.5e-01 | 14.7 | 2.4 | 0.097 |
| Complex linear system | CLIN | 1 | 1 | 30 | 12 | 64 | 5.3e-07 | 0.51 | 0.41 | 0.00059 |
| Complex linear system | CLIN | 10 | 1 | 30 | 12 | 640 | 1.9e-02 | 1.3 | 0.59 | 0.0063 |
| Complex linear system | CLIN | 20 | 2 | 45 | 18 | 1280 | 4.1e-02 | 8.0 | 1.4 | 0.033 |
| Cubic decay | A2 | 20 | 1 | 30 | 12 | 702 | 5.0e-05 | 1.5 | 0.57 | 0.0069 |
| Curve on a torus | B4 | 20 | 4 | 100 | 40 | 4753 | 2.0e-08 |  | 62.4 | 8.3 |
| Duffing equation | E3 | 20 | 4 | 100 | 40 | 2560 | 2.0e-04 |  | 17.2 | 1.5 |
| Exponential function | EXP | 1 | 1 | 30 | 12 | 64 | 3.7e-07 | 0.52 | 0.42 | 0.00024 |
| Exponential function | EXP | 10 | 1 | 30 | 12 | 640 | 5.6e-03 | 1.4 | 0.53 | 0.0030 |
| Exponential function | DECAY | 1 | 1 | 30 | 12 | 142 | 3.0e-05 | 0.60 | 0.42 | 0.00066 |
| Exponential function | A1 | 20 | 2 | 45 | 18 | 641 | 1.3e-02 | 3.3 | 0.59 | 0.0056 |
| Falling body | E4 | 20 | 1 | 30 | 12 | 3493 | 4.8e-03 | 7.0 | 2.5 | 0.080 |
| Growth with rate cos t | A3 | 20 | 2 | 45 | 18 | 1877 | 3.0e-02 | 16.4 | 2.3 | 0.080 |
| Heat equation | C3 | 20 | 5 | 150 | 60 | 2560 | 1.1e-09 |  | 59.5 | 2.6 |
| Heat equation | C4 | 20 | 5 | 150 | 60 | 2560 | 4.4e-09 |  | >300 | 50.6 |
| Linear chemical reaction | B2 | 20 | 4 | 100 | 40 | 2560 | 5.1e-01 | 278.1 | 9.0 | 0.36 |
| Linear oscillator | OSC | 10 | 1 | 30 | 12 | 334 | 1.5e-02 | 0.81 | 0.48 | 0.0023 |
| Linear oscillator | OSC | 20 | 2 | 45 | 18 | 661 | 6.1e-02 | 4.1 | 0.84 | 0.011 |
| Linear oscillator | OSC | 50 | 4 | 100 | 40 | 1614 | 2.6e-02 | 194.2 | 4.1 | 0.12 |
| Logistic equation | LOGISTIC | 1 | 1 | 30 | 12 | 233 | 3.3e-05 | 0.98 | 0.45 | 0.0021 |
| Logistic equation | LOGISTIC | 10 | 4 | 100 | 40 | 2537 | 1.7e-03 | >300 | 7.1 | 0.61 |
| Logistic equation | A4 | 20 | 1 | 30 | 12 | 640 | 1.0e-04 | 1.1 | 0.53 | 0.0050 |
| Lorenz system | LORENZ | 1 | 3 | 67 | 27 | 976 | 2.9e-06 | 159.8 | 3.8 | 0.36 |
| Lorenz system | LORENZ1 | 1/10 | 1 | 30 | 12 | 103 | 3.6e-06 | 0.98 | 0.45 | 0.0038 |
| Lorenz system | LORENZ1 | 1/2 | 1 | 30 | 12 | 695 | 6.2e-02 | 5.2 | 0.84 | 0.035 |
| Lorenz system | LORENZ1 | 1 | 2 | 45 | 18 | 1207 | 1.9e-02 | 40.0 | 2.2 | 0.17 |
| Lorenz system | LORENZ2 | 1/2 | 1 | 30 | 12 | 567 | 5.7e-02 | 4.3 | 0.80 | 0.028 |
| Lorenz system | LORENZ2 | 2 | 4 | 100 | 40 | 1841 | 9.8e-08 |  | 15.5 | 1.5 |
| Lotka-Volterra system | LV | 2 | 1 | 30 | 12 | 256 | 2.9e-05 | 1.1 | 0.49 | 0.0039 |
| Lotka-Volterra system | LV | 10 | 2 | 45 | 18 | 1280 | 1.6e-02 | 18.1 | 1.7 | 0.088 |
| Lotka-Volterra system | LOVO | 91/25 | 3 | 67 | 27 | 466 | 1.1e-06 | 35.9 | 1.6 | 0.11 |
| Lotka-Volterra system | B1 | 20 | 4 | 100 | 40 | 3340 | 2.6e-04 |  | 18.2 | 2.0 |
| Nonlinear chemical reaction | B3 | 20 | 2 | 45 | 18 | 1280 | 5.3e-03 | 10.8 | 1.8 | 0.061 |
| Planets, five | C5 | 20 |  |  |  |  |  |  |  | >300 |
| Pursuit curve | E5 | 20 | 1 | 30 | 12 | 2201 | 1.4e-03 | 5.0 | 2.0 | 0.057 |
| Quadratic decay | SQUARE | 1 | 1 | 30 | 12 | 214 | 1.1e-05 | 0.88 | 0.45 | 0.0020 |
| Radioactive decay chain | C1 | 20 | 3 | 67 | 27 | 1280 | 5.5e-04 | 37.8 | 6.7 | 0.39 |
| Radioactive decay chain | C2 | 20 | 7 | 337 | 100 | 10240 | 1.2e-06 |  | >300 | 34.8 |
| Rigid body | B5 | 20 | 3 | 67 | 27 | 1281 | 1.4e-05 | 106.8 | 4.2 | 0.38 |
| Spiral curve | A5 | 20 | 1 | 30 | 12 | 2341 | 5.5e-03 | 8.9 | 2.4 | 0.090 |
| Tangent | RIC | 1 | 1 | 30 | 12 | 87 | 9.6e-07 | 0.60 | 0.43 | 0.00066 |
| Tangent | RIC | 3/2 | 1 | 30 | 12 | 295 | 7.8e-05 | 1.3 | 0.47 | 0.0036 |
| Two-body orbit | D1 | 20 | 4 | 100 | 40 | 20015 | 1.7e-06 |  | >300 | 63.8 |
| Two-body orbit | D2 | 20 | 4 | 100 | 40 | 25102 | 1.0e-02 |  | >300 | 88.6 |
| Two-body orbit | D3 | 20 |  |  |  |  |  |  |  | >300 |
| Two-body orbit | D4 | 20 |  |  |  |  |  |  |  | >300 |
| Two-body orbit | D5 | 20 |  |  |  |  |  |  |  | >300 |
| Van der Pol oscillator | VDP | 1 | 1 | 30 | 12 | 64 | 4.7e-07 | 0.55 | 0.41 | 0.00099 |
| Van der Pol oscillator | VDP | 10 | 1 | 30 | 12 | 640 | 7.2e-02 | 2.3 | 0.61 | 0.010 |
| Van der Pol oscillator | VDP | 20 | 3 | 67 | 27 | 1861 | 1.1e-05 | 125.9 | 4.3 | 0.39 |
| Van der Pol oscillator | VDP2 | 7 | 2 | 45 | 18 | 2111 | 1.9e-02 | 35.8 | 2.7 | 0.21 |
| Van der Pol oscillator | VDP3 | 8 | 4 | 100 | 40 | 4036 | 1.1e-08 |  | 24.5 | 2.7 |
| Van der Pol oscillator | E2 | 20 | 4 | 100 | 40 | 5666 | 2.9e-01 |  | 30.6 | 3.4 |

## Lower bounds on the blow-up time

The target time is beyond the blow-up, so that the runs stop when the precision wmax is not enough anymore. Distance is the distance of the time reached to the blow-up time. All runs have Nmax = 100.

| Problem | Name | wmax | Attempts | N | Steps | Time reached | Distance | Rocq Stdlib (s) | Rocq Bignums (s) | OCaml (s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Collision with the sun | COLLISION | 28 | 1 | 12 | 1455 | 1.11030578 | 4.1e-04 | 23.5 | 1.6 | 0.11 |
| Collision with the sun | COLLISION | 36 | 2 | 15 | 3608 | 1.11070339 | 1.7e-05 | 270.9 | 7.1 | 0.99 |
| Collision with the sun | COLLISION | 44 | 2 | 18 | 9143 | 1.11071985 | 8.8e-07 | >300 | 40.5 | 11.6 |
| Collision with the sun | COLLISION | 60 |  |  |  |  |  |  |  | >300 |
| Cooperating populations | COOP | 28 | 1 | 12 | 652 | 1.17977905 | 1.6e-03 | 6.7 | 0.89 | 0.024 |
| Cooperating populations | COOP | 36 | 2 | 15 | 914 | 1.18127155 | 1.2e-04 | 33.2 | 1.6 | 0.084 |
| Cooperating populations | COOP | 44 | 2 | 18 | 1161 | 1.18137729 | 9.8e-06 | 95.2 | 2.2 | 0.14 |
| Cooperating populations | COOP | 60 | 3 | 24 | 1615 | 1.18138695 | 1.1e-07 | >300 | 5.7 | 0.44 |
| Heat equation with source | HEATBLOW | 28 | 1 | 12 | 510 | 1.07025146 | 7.1e-03 | 10.3 | 1.4 | 0.093 |
| Heat equation with source | HEATBLOW | 36 | 2 | 15 | 782 | 1.07691574 | 4.7e-04 | 59.9 | 3.7 | 0.36 |
| Heat equation with source | HEATBLOW | 44 | 2 | 18 | 1046 | 1.07735347 | 3.3e-05 | 187.7 | 5.1 | 0.61 |
| Heat equation with source | HEATBLOW | 60 | 3 | 24 | 1530 | 1.07738608 | 2.7e-07 |  | 17.6 | 2.0 |
| Interacting waves, three | WAVES | 28 | 1 | 12 | 656 | 0.50790405 | 7.4e-04 | 9.8 | 0.90 | 0.037 |
| Interacting waves, three | WAVES | 36 | 2 | 15 | 895 | 0.50858020 | 6.4e-05 | 51.9 | 2.2 | 0.12 |
| Interacting waves, three | WAVES | 44 | 2 | 18 | 1127 | 0.50863802 | 6.6e-06 | 145.1 | 2.7 | 0.20 |
| Interacting waves, three | WAVES | 60 | 3 | 24 | 1561 | 0.50864453 | 8.6e-08 | >300 | 7.8 | 0.61 |
| Painleve equation, first | PAINLEVE | 28 | 1 | 12 | 7456 | 2.48306274 | 1.3e-01 | 38.4 | 11.4 | 1.7 |
| Painleve equation, first | PAINLEVE | 32 | 2 | 13 | 12231 | 2.51980590 | 9.6e-02 | 136.0 | 31.9 | 5.9 |
| Painleve equation, first | PAINLEVE | 36 | 2 | 15 | 36560 | 2.56389713 | 5.2e-02 |  |  | 148.4 |
| Painleve equation, first | PAINLEVE | 44 |  |  |  |  |  |  |  | >300 |
| Painleve equation, first | PAINLEVE | 60 |  |  |  |  |  |  |  | >300 |
| Riccati equation y'=t^2+y^2 | y'=t^2+y^2 | 28 | 1 | 12 | 807 | 2.00073242 | 2.4e-03 | 4.1 | 0.77 | 0.021 |
| Riccati equation y'=t^2+y^2 | y'=t^2+y^2 | 36 | 2 | 15 | 1102 | 2.00296974 | 1.8e-04 | 20.0 | 1.6 | 0.062 |
| Riccati equation y'=t^2+y^2 | y'=t^2+y^2 | 44 | 2 | 18 | 1375 | 2.00313198 | 1.5e-05 | 56.7 | 2.1 | 0.11 |
| Riccati equation y'=t^2+y^2 | y'=t^2+y^2 | 60 | 3 | 24 | 1873 | 2.00314718 | 1.7e-07 | >300 | 5.1 | 0.34 |
| Tangent | RIC | 28 | 1 | 12 | 689 | 1.56930541 | 1.5e-03 | 3.9 | 0.60 | 0.013 |
| Tangent | RIC | 36 | 2 | 15 | 954 | 1.57069015 | 1.1e-04 | 19.0 | 1.0 | 0.043 |
| Tangent | RIC | 44 | 2 | 18 | 1198 | 1.57078731 | 9.0e-06 | 52.1 | 1.5 | 0.075 |
| Tangent | RIC | 60 | 3 | 24 | 1651 | 1.57079622 | 1.0e-07 | >300 | 3.6 | 0.25 |
| Van der Pol oscillator | VDPBACK | 28 | 1 | 12 | 11275 | 1.70426368 | 2.6e-02 |  | 29.6 | 6.9 |
| Van der Pol oscillator | VDPBACK | 36 |  |  |  |  |  |  |  | >300 |
| Van der Pol oscillator | VDPBACK | 44 |  |  |  |  |  |  |  | >300 |
| Van der Pol oscillator | VDPBACK | 60 |  |  |  |  |  |  |  | >300 |

## Proofs of lower bounds on the blow-up time

Time to check the proofs in [blowup.v](../blowup.v) that the solution exists on [0, T]. All runs have Nmax = 100 and wmax = 1000.

| Problem | Name | T | Attempts | w | N | Steps | Rocq Stdlib (s) | Rocq Bignums (s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Collision with the sun | COLLISION | 1 | 1 | 30 | 12 | 251 | 1.7 | 0.55 |
| Collision with the sun | COLLISION | 1.1 | 1 | 30 | 12 | 587 | 5.4 | 0.90 |
| Collision with the sun | COLLISION | 1.11 | 1 | 30 | 12 | 1261 | 20.3 | 1.6 |
| Collision with the sun | COLLISION | 1.1107 | 2 | 45 | 18 | 3471 | >300 | 9.3 |
| Cooperating populations | COOP | 1.1 | 1 | 30 | 12 | 261 | 1.5 | 0.54 |
| Heat equation with source | HEATBLOW | 1 | 1 | 30 | 12 | 270 | 4.2 | 0.94 |
| Heat equation with source | HEATBLOW | 1.07 | 1 | 30 | 12 | 505 | 10.2 | 1.5 |
| Heat equation with source | HEATBLOW | 1.077 | 2 | 45 | 18 | 805 | 116.9 | 4.7 |
| Heat equation with source | HEATBLOW | 1.0773 | 2 | 45 | 18 | 954 | 160.6 | 5.3 |
| Interacting waves, three | WAVES | 0.5 | 1 | 30 | 12 | 404 | 4.5 | 0.60 |
| Painleve equation, first | PAINLEVE | 2 | 1 | 30 | 12 | 744 | 2.3 | 0.74 |
| Painleve equation, first | PAINLEVE | 2.3 | 1 | 30 | 12 | 2074 | 7.5 | 1.8 |
| Painleve equation, first | PAINLEVE | 2.4 | 1 | 30 | 12 | 3865 | 17.2 | 4.2 |
| Painleve equation, first | PAINLEVE | 2.5 | 2 | 45 | 18 | 9183 | 226.2 | 21.4 |
| Riccati equation y'=t^2+y^2 | y'=t^2+y^2 | 1.9 | 1 | 30 | 12 | 385 | 1.4 | 0.55 |
| Riccati equation y'=t^2+y^2 | y'=t^2+y^2 | 2 | 1 | 30 | 12 | 783 | 4.1 | 0.76 |
| Riccati equation y'=t^2+y^2 | y'=t^2+y^2 | 2.002 | 2 | 45 | 18 | 891 | 23.5 | 1.5 |
| Riccati equation y'=t^2+y^2 | y'=t^2+y^2 | 2.003 | 2 | 45 | 18 | 1118 | 35.8 | 1.7 |
| Tangent | RIC | 1.5 | 1 | 30 | 12 | 295 | 1.2 | 0.46 |
| Tangent | RIC | 1.57 | 2 | 45 | 18 | 753 | 22.6 | 1.0 |
| Tangent | RIC | 1.5707 | 2 | 45 | 18 | 965 | 34.1 | 1.2 |
| Tangent | RIC | 1.57079 | 3 | 67 | 27 | 1238 | 274.1 | 2.9 |
| Van der Pol oscillator | VDPBACK | 1.5 | 1 | 30 | 12 | 988 | 4.3 | 0.90 |

## Runs with fixed parameters

The order N, the precision w and the step sizes 2^-j h_max are fixed.

| Problem | Name | T | w | N | j | Steps | Radius | Rocq Stdlib (s) | Rocq Bignums (s) | OCaml (s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Complex linear system | CLIN | 100 | 220 | 40 | 3 | 51200 | 4.7e-15 |  | 257.8 | 5.8 |
| Exponential function | EXP | 50 | 100 | 40 | 0 | 3200 | 2.5e-06 | >300 | 4.2 | 0.10 |
| Laub-Loomis model | LAUB | 20 | 170 | 60 | 0 | 3100 | 8.9e-08 |  | 76.0 | 6.1 |
| Linear oscillator | OSC | 100 | 260 | 40 | 4 | 51201 | 9.3e-29 |  | 246.1 | 3.9 |
| Linear oscillator | ROT | 100 | 220 | 40 | 3 | 51200 | 3.7e-20 |  | 149.0 | 3.3 |
| Lorenz system | LORENZ1 | 1 | 75 | 25 | 0 | 1207 | 4.6e-07 | 157.7 | 3.1 | 0.30 |
| Lorenz system | BUTTERFLY | 2 | 110 | 28 | 1 | 3574 | 6.4e-10 | >300 | 12.4 | 1.0 |
| Planets, five | C5 | 20 | 50 | 14 | 0 |  |  |  |  | >300 |
| Quadrotor | QUAD | 5 | 180 | 72 | 0 | 5120 | 1.5e-09 |  | >300 | 91.9 |
| Quadrotor | QUAD2 | 5 | 180 | 72 | 0 | 5723 | 8.2e-02 |  |  | 260.5 |
| Robertson reaction | ROBE | 1 | 200 | 40 | 0 | 32768 | 2.3e-15 |  | >300 | 32.9 |
| Robertson reaction | ROBE2 | 0.01 | 200 | 40 | 0 | 20972 | 1.5e-24 |  | >300 | 22.8 |
| Robertson reaction | ROBE3 | 1e-05 | 200 | 40 | 0 | 2685 | 6.8e-31 |  | 66.3 | 3.1 |
| Three bodies, figure eight | FIGURE8 | 6.3259 | 100 | 30 | 0 | 25640 | 4.6e-03 |  |  | 218.1 |
| Van der Pol oscillator | VDP | 20 | 75 | 25 | 0 | 1861 | 2.1e-07 | 116.3 | 3.2 | 0.30 |
| Van der Pol oscillator | VDP | 40 | 150 | 40 | 1 | 10012 | 1.3e-12 |  | 55.7 | 4.1 |
| Van der Pol oscillator | VDP2 | 20 | 160 | 40 | 1 | 11417 | 5.0e-13 |  | 70.9 | 5.0 |
| Van der Pol oscillator | VDP2 | 40 | 260 | 60 | 1 | 22718 | 3.1e-07 |  | >300 | 25.6 |
| Van der Pol oscillator | VDP3 | 20 | 220 | 60 | 1 | 19683 | 9.0e-16 |  | >300 | 23.0 |
| Van der Pol oscillator | VDP3 | 40 | 370 | 90 | 1 | 38616 | 5.7e-05 |  |  | 108.0 |
| Van der Pol oscillators, coupled | CVDP1 | 7 | 90 | 25 | 0 | 2217 | 1.2e-05 | >300 | 8.2 | 0.80 |
| Van der Pol oscillators, coupled | CVDP2 | 8 | 120 | 30 | 1 | 8436 | 2.5e-10 |  | 47.6 | 5.0 |
| Van der Pol oscillators, coupled | CVDP3 | 7 | 90 | 25 | 0 | 2690 | 4.3e-03 | >300 | 10.2 | 1.0 |

## Digits of constants

Each constant is the solution of an initial value problem at time 1. The time is that for an interval with n decimal digits that contains it. All runs have Nmax = 100 and wmax = 1000.

| Name | Digits | Rocq Stdlib (s) | Rocq Bignums (s) | OCaml (s) |
|---|---:|---:|---:|---:|
| e | 10 | 1.5 | 0.46 | 0.0013 |
| e | 20 | 7.3 | 0.48 | 0.0022 |
| e | 50 | 144.9 | 0.95 | 0.0093 |
| e | 100 | >300 | 3.5 | 0.066 |
| e | 200 |  | 125.8 | 3.9 |
| pi | 10 | 35.1 | 1.6 | 0.089 |
| pi | 20 | 242.0 | 3.5 | 0.23 |
| pi | 50 | >300 | 22.7 | 1.3 |
| pi | 100 |  | 181.9 | 6.1 |
| pi | 200 |  | >300 | 40.5 |
| i^i | 10 | 10.4 | 1.1 | 0.048 |
| i^i | 20 | 289.1 | 4.0 | 0.29 |
| i^i | 50 | >300 | 28.3 | 1.6 |
| i^i | 100 |  | 227.3 | 9.5 |
| i^i | 200 |  | >300 | 52.7 |
| ln(2) | 10 | 2.4 | 0.55 | 0.0067 |
| ln(2) | 20 | 62.1 | 1.2 | 0.040 |
| ln(2) | 50 | >300 | 5.3 | 0.23 |
| ln(2) | 100 |  | 35.6 | 1.3 |
| ln(2) | 200 |  | >300 | 8.8 |
| sqrt(2) | 10 | 3.3 | 0.61 | 0.010 |
| sqrt(2) | 20 | 84.5 | 1.6 | 0.073 |
| sqrt(2) | 50 | >300 | 7.6 | 0.40 |
| sqrt(2) | 100 |  | 58.5 | 1.9 |
| sqrt(2) | 200 |  | >300 | 15.6 |
| Omega | 10 | 27.8 | 2.2 | 0.14 |
| Omega | 20 | >300 | 8.9 | 0.74 |
| Omega | 50 |  | 70.9 | 4.3 |
| Omega | 100 |  | >300 | 20.2 |
| Omega | 200 |  |  | 144.8 |
| Catalan | 10 | 13.0 | 1.8 | 0.087 |
| Catalan | 20 | 54.8 | 2.5 | 0.16 |
| Catalan | 50 | >300 | 9.3 | 0.57 |
| Catalan | 100 |  | 239.7 | 7.9 |
| Catalan | 200 |  | >300 | 51.5 |

## Comparison of compute, vm_compute and native_compute

All with `standard_arithmetic`. `compute` needs neither the virtual machine nor a compiler. The proofs show that the solution exists on [0, T]; in the first column the kernel checks them with its basic evaluation, as with `exact_no_check (eq_refl true)`. All runs have Nmax = 100 and wmax = 1000.

| Problem | Name | Kind | T | Steps | compute (s) | vm_compute (s) | native_compute (s) |
|---|---|---|---:|---:|---:|---:|---:|
| Exponential function | EXP | run | 1 | 64 | 2.8 | 0.30 | 0.50 |
| Lotka-Volterra system | LV | run | 2 | 256 | 25.9 | 2.2 | 1.1 |
| Tangent | RIC | run | 1 | 87 | 6.0 | 0.65 | 0.57 |
| Tangent | RIC | proof | 1/2 | 32 | 2.4 | 0.15 | 0.45 |
| Tangent | RIC | proof | 1 | 87 | 7.6 | 0.55 | 0.54 |
| Tangent | RIC | proof | 3/2 | 295 | 34.0 | 2.6 | 1.2 |
| Van der Pol oscillator | VDP | run | 1 | 64 | 5.1 | 0.47 | 0.55 |
