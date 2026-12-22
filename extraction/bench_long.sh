#!/bin/sh
# longer runs, only in OCaml, one after the other; with "all" also Lorenz until time 5 (6 minutes)
cd "$(dirname "$0")" || exit 1
b() { ./main bench "$@"; }
r() { ./main run "$@" 1000000 2>&1 > /dev/null | tail -1 | sed "s|^|$*: |"; }
b tan 20 2 100000 44
b riccati 20 3 100000 44
r exp 40 100 80 8 50
r sincos 40 220 180 8 100
r rot 40 220 180 8 100
r spiral 40 220 180 8 100
r vdp 24 100 70 8 20
r vdp 30 150 120 8 40
r lorenz 16 110 80 8 1
if [ "$1" = all ]; then r butterfly 20 164 138 8 5; fi
