#!/bin/bash
# Exact runs over the Cauchy reals and the ball reals against the ball solver, at most
# 20 s for each run and four at a time.  Usage: make exact && ./bench_exact.sh
cd "$(dirname "$0")" || exit 1
run() { timeout 20 ./exact $1 ; [ $? = 124 ] && printf "%-4s %-7s steps %s  precision 2^-%-3s not finished in 20 s\n" $1; }
export -f run
{ for s in exp ric osc; do
    for a in "cauchy 1 2" "cauchy 1 4" "cauchy 2 2" "ball 1 2" "ball 1 4" "ball 2 2" "solver 1 10" "solver 20 10"; do
      echo "$s $a"
    done
  done; } | xargs -P 4 -I{} bash -c 'run "{}"' | sort
