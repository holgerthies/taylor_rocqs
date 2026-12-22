#!/bin/sh
# the same runs in OCaml and in Rocq (bench.v); prints the times and compares the results
cd "$(dirname "$0")" || exit 1
while read -r s n t k w; do ./main bench "$s" "$n" "$t" "$k" "$w"; done > bench_ocaml.txt <<END
exp 40 35/32 1000 40
tan 40 57/64 1000 40
sincos 40 21/8 1000 40
sincos 40 5/8 1000 160
vdp 20 5/8 1000 40
vdp 20 5/8 1000 80
lorenz 20 5/512 1000 40
spiral 20 1 1000 40
spiral 20 4 1000 80
END
rocq c -R ../theories TR -R . TRExtraction bench.v > bench_rocq.txt 2>&1 || { cat bench_rocq.txt; exit 1; }
python3 - <<'END'
import re
o, r = open('bench_ocaml.txt').read(), open('bench_rocq.txt').read()
runs = re.findall(r'(.*): run ([\d.]+)s\n(.*)', o)
rs = re.findall(r'\n *= *([\s\S]*?)\n *: [\s\S]*?Finished transaction in ([\d.]+) secs', '\n' + r)
nums = lambda x: re.findall(r'-?\d+', x)
print(f'{"run":38}{"Rocq":>9}{"OCaml":>9}{"factor":>8}  same result')
for (name, ot, res), (val, t) in zip(runs, rs, strict=True):
    a, b = nums(res.replace('/1,', ',')), nums(val.replace('%nat', ''))
    print(f'{name:38}{float(t):>8.2f}s{float(ot):>8.4f}s{float(t)/float(ot):>8.0f}  {a == b}')
END
