#!/bin/sh
# longer runs, only in OCaml, one after the other; with "all" also the shifted Lorenz system until time 2 (2 minutes)
cd "$(dirname "$0")" || exit 1
b() { ./main bench "$@"; }
r() { ./main run "$@" 1000000 2>&1 > /dev/null | tail -1 | sed "s|^|$*: |"; }
b tan 20 2 100000 44
b riccati 20 3 100000 44
r exp 40 100 0 50
r sincos 40 260 4 100
r rot 40 220 3 100
r spiral 40 220 3 100
r vdp 25 75 0 20
r vdp 40 150 1 40
r lorenz 25 75 0 1
if [ "$1" = all ]; then r butterfly 28 110 1 2; fi
