#!/usr/bin/env python3
"""Runs the benchmarks and prints the tables of the paper, and some more.

usage: benchmarks/run.py [TABLE ...] [options]

  runs      runs of the solver until a time T, for all test systems
  blowup    how close the runs get to a blow-up time
  proofs    time to check the proofs in blowup.v that a solution exists on [0, T]  (only Rocq)
  verified  comparison with other formally verified solvers
  others    comparison with VSPODE and VNODE
  long      longer runs at a fixed order and precision
  exact     exact runs over the Cauchy reals and the ball reals, compared to the ball solver

Without a TABLE all of them are run.

  --rocq       run also inside Rocq (vm_compute), and check that the results are the same
  --limit S    stop every single run after S seconds (default 20; the paper needs 600),
               in the table exact after at most 60 seconds
  --only NAME  only the systems with this name, for example --only VDP
  --latex      print the rows for LaTeX
  --save DIR   also write each table to DIR/TABLE.txt

Needs the library (make in the repository root), and zarith and ocamlfind for the extracted
programs, which are built if necessary.  The runs are made one after the other, so that they
do not disturb each other; short OCaml runs are repeated, and the average is printed.
Entries -- were not run, >20 were stopped at the limit, and runs that did not reach T are
marked as not reached.
"""
import argparse
import math
import os
import re
import subprocess
import sys
import tempfile
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
MAIN = os.path.join(ROOT, 'extraction', 'main')
EXACT = os.path.join(HERE, 'exact')
STEPS = 100000

# name in the paper, name in testsystems.v, times, and the times that are also run in Rocq
SYSTEMS = [
    ('EXP', 'exp', ['1', '10'], ['1', '10']),
    ('RIC', 'ric', ['1', '3/2'], ['1', '3/2']),
    ('OSC', 'osc', ['10', '20', '50'], ['10', '20']),
    ('VDP', 'vdp', ['1', '10', '20'], ['1', '10']),
    ('LORENZ', 'lorenz', ['1/10', '1/2', '1'], ['1/10']),
    ('CLIN', 'clin', ['1', '10', '20'], ['1', '10']),
    ('DECAY', 'decay', ['1'], ['1']),
    ('SQUARE', 'square', ['1'], ['1']),
    ('LOGISTIC', 'logistic', ['1', '10'], ['1']),
    ('LV', 'lv', ['2', '10'], ['2']),
    ('LORENZ2', 'lorenz2', ['1/2', '2'], []),
    ('LORENZ3', 'lorenz3', ['1'], []),
    ('VDP2', 'vdp2', ['7'], []),
    ('VDP3', 'vdp3', ['8'], []),
]
# name, system, a time beyond the blow-up, the blow-up time
BLOWUP = [('RIC', 'ric', '15708/10000', math.pi / 2), ("y'=t^2+y^2", 'blow', '20032/10000', 2.0031473594)]
# times reported in the papers cited there
VERIFIED = [('EXP', 'exp', '1/2', 'C-CoRN 10 min, Minlog 3 s', True), ('OSC', 'osc', '62832/10000', 'Minlog 30 min', True),
            ('VDP2', 'vdp2', '7', 'Isabelle/HOL 1.4 s', False), ('VDP3', 'vdp3', '8', 'Isabelle/HOL 2.0 s', False)]
OTHERS = [('DECAY', 'decay', '1', '0.013', '0.012'), ('SQUARE', 'square', '1', '0.073', '0.018'),
          ('LOGISTIC', 'logistic', '10', '0.150', '0.039'), ('LV', 'lv', '10', '0.59', '--'),
          ('LORENZ2', 'lorenz2', '2', '2.66', '--')]
# name, system, order, precision, j, time
LONG = [('EXP', 'exp', 40, 100, 0, '50'), ('OSC', 'osc', 40, 260, 4, '100'), ('ROT', 'rot', 40, 220, 3, '100'),
        ('CLIN', 'clin', 40, 220, 3, '100'), ('VDP', 'vdp', 25, 75, 0, '20'), ('VDP', 'vdp', 40, 150, 1, '40'),
        ('LORENZ', 'lorenz', 25, 75, 0, '1'), ('BUTTERFLY', 'butterfly', 28, 110, 1, '2'),
        ('VDP2', 'vdp2', 40, 160, 1, '20'), ('VDP2', 'vdp2', 60, 260, 1, '40'), ('VDP3', 'vdp3', 60, 220, 1, '20'),
        ('VDP3', 'vdp3', 90, 370, 1, '40'), ('CVDP1', 'cvdp1', 25, 90, 0, '7'), ('CVDP2', 'cvdp2', 30, 120, 1, '8'),
        ('LAUB', 'laub', 60, 170, 0, '20'), ('ROBE', 'robe', 40, 200, 0, '1'),
        ('QUAD', 'quad', 72, 180, 0, '5'), ('QUAD2', 'quad2', 72, 180, 0, '5'),
        ('FIGURE8', 'figure8', 30, 100, 0, '63259/10000')]


def program(cmd, limit, **kw):
    """the output of a program, or None if it was stopped at the limit"""
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=limit, **kw)
    except subprocess.TimeoutExpired:
        return None
    if r.returncode:
        sys.exit(f'{" ".join(cmd)} failed:\n{r.stdout[-2000:]}{r.stderr[-2000:]}')
    return r.stdout + r.stderr


def seconds(t):
    """at least two significant digits"""
    return f'{t:.{max(1, 1 - math.floor(math.log10(t)))}f}' if t > 0 else '0'


def rocq_seconds(out):
    """the time printed by Time"""
    return float(re.search(r'Finished transaction in ([\d.]+) secs', out)[1])


class Bench:
    def __init__(self, opt):
        self.opt = opt
        self.done = {}

    def ocaml(self, system, order, t, wmax):
        """a run of choose_steps by the extracted program"""
        key = (system, order, t, wmax)
        if key not in self.done:
            out = program([MAIN, 'bench', system, str(order), t, str(STEPS), str(wmax)], self.opt.limit)
            r = None
            if out is not None:
                sec, a, w, k, tn, td, balls = re.search(
                    r': ([\d.]+)s, .*\n  = \((\d+), (\d+), (\d+), (\d+)/(\d+), \[(.*)\]\)', out).groups()
                b = [int(x) for x in re.findall(r'-?\d+', balls)]
                r = dict(attempts=int(a), w=int(w), steps=int(k), time=Fraction(int(tn), int(td)), balls=b,
                         radius=max(b[1::2]) / 2 ** int(w), sec=float(sec))
            self.done[key] = r
        return self.done[key]

    def until(self, system, t):
        """the run until T with Nmax = 20 and wmax = 1000, and its time or why there is none"""
        r = self.ocaml(system, 20, t, 1000)
        if r is None:
            return None, self.over()
        if r['time'] < Fraction(t):
            return None, 'not reached'
        return r, seconds(r['sec'])

    def rocq(self, system, order, t, wmax):
        """the same run with vm_compute: its seconds and the time it reached, checked against
        the extracted program"""
        cx = system in ('clin', 'rot')
        q = Fraction(t)
        src = f'''From Stdlib Require Import ZArith QArith List.
Require Import tuple polyivp complex ball ballreals coefficients ballsolver real_solver complexball complex_solver streaming testsystems.
Definition D := prepare (E := {"@cx BRealConstructive" if cx else "BR"}) {system}_ivp {order}.
Time Eval vm_compute in (let '(a, w, k, t, l) := endpoint_row (Bt := {"cball" if cx else "ball"}) D ({q.numerator} # {q.denominator}) (Z.to_nat {STEPS}) {wmax}
  in (a, w, k, Qnum t, Qden t, l)).
'''
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, 'bench_run.v'), 'w') as f:
                f.write(src)
            out = program(['rocq', 'c', '-w', 'none', '-R', os.path.join(ROOT, 'theories'), 'TR', os.path.join(d, 'bench_run.v')],
                          self.opt.limit)
        if out is None:
            return None
        val = re.search(r'=\s*([\s\S]*?)\n\s*: ', out)[1]
        nums = [int(x) for x in re.findall(r'-?\d+', re.sub(r'%\w+', '', val))]
        r = self.ocaml(system, order, t, wmax)
        if r:
            if nums != [r['attempts'], r['w'], r['steps'], r['time'].numerator, r['time'].denominator] + r['balls']:
                sys.exit(f'{system} until {t}: the results of Rocq and OCaml are different')
        return rocq_seconds(out), Fraction(nums[3], nums[4])

    def rocq_entry(self, wanted, *run, must_reach=True):
        if not (self.opt.rocq and wanted):
            return '--'
        r = self.rocq(*run)
        if r is None:
            return self.over()
        sec, reached = r
        return seconds(sec) if reached >= Fraction(run[2]) or not must_reach else 'not reached'

    def over(self, limit=None):
        return f'>{limit or self.opt.limit:g}'

    def names(self, rows):
        return [r for r in rows if not self.opt.only or r[0].lower() == self.opt.only.lower()]

    # the tables: a title, the heads of the columns, and the rows
    def runs(self):
        yield 'Runs of the solver until time T, with Nmax = 20 and wmax = 1000'
        yield ['Name', 'T', 'Attempts', 'w', 'Steps', 'Radius', 'Rocq (s)', 'OCaml (s)']
        for name, system, times, inside in self.names(SYSTEMS):
            for t in times:
                r, sec = self.until(system, t)
                q = self.rocq_entry(t in inside, system, 20, t, 1000)
                yield [name, t, r['attempts'], r['w'], r['steps'], f'{r["radius"]:.1e}', q, sec] if r else \
                    [name, t, '--', '--', '--', '--', q, sec]

    def blowup(self):
        yield 'Lower bounds on the blow-up time, with Nmax = 20'
        yield ['Equation', 'wmax', 'Attempts', 'Steps', 'Time reached', 'Distance', 'Rocq (s)', 'OCaml (s)']
        for name, system, t, end in self.names(BLOWUP):
            for wmax in (28, 36, 44, 60):
                r = self.ocaml(system, 20, t, wmax)
                q = self.rocq_entry(wmax < 60, system, 20, t, wmax, must_reach=False)
                yield [name, wmax, r['attempts'], r['steps'], f'{math.floor(r["time"] * 10**8) / 10**8:.8f}',
                       f'{end - float(r["time"]):.1e}', q, seconds(r['sec'])] if r else [name, wmax, '--', '--', '--', '--', q, self.over()]

    def proofs(self):
        yield 'Time to check the proofs in blowup.v that the solution exists on [0, T]'
        yield ['Equation', 'T', 'Attempts', 'w', 'Steps', 'Proof (s)']
        text = open(os.path.join(HERE, 'blowup.v')).read()
        head = text[text.index('From Stdlib'):text.index('(* y\' = 1 + y^2')]
        for thm in re.findall(r'Theorem [\s\S]*?Qed\.', text):
            system, n, d = re.search(r'apply \((\w+)_exists \((\d+) # (\d+)\)', thm).groups()
            name = {'ric': 'RIC', 'blow': "y'=t^2+y^2"}[system]
            if self.opt.only and name.lower() != self.opt.only.lower():
                continue
            t = Fraction(int(n), int(d))
            r, _ = self.until(system, str(t))
            sec = '--'
            if self.opt.rocq:
                with tempfile.TemporaryDirectory() as tmp:
                    with open(os.path.join(tmp, 'bench_proof.v'), 'w') as f:
                        f.write(head + thm + '\n')
                    out = program(['rocq', 'c', '-w', 'none', '-R', os.path.join(ROOT, 'theories'), 'TR',
                                   os.path.join(tmp, 'bench_proof.v')], self.opt.limit)
                sec = self.over() if out is None else seconds(rocq_seconds(out))
            yield [name, f'{float(t):g}'] + ([r['attempts'], r['w'], r['steps']] if r else ['--'] * 3) + [sec]

    def verified(self):
        yield 'Formally verified solvers until time T, compared to our solver'
        yield ['Name', 'T', 'Reported', 'Rocq (s)', 'OCaml (s)']
        for name, system, t, reported, inside in self.names(VERIFIED):
            yield [name, f'{float(Fraction(t)):g}', reported, self.rocq_entry(inside, system, 20, t, 1000),
                   self.until(system, t)[1]]

    def others(self):
        yield 'Times in seconds reported by Lin and Stadtherr (2007), compared to our solver'
        yield ['Name', 'T', 'VSPODE', 'VNODE', 'OCaml (s)']
        for name, system, t, vspode, vnode in self.names(OTHERS):
            yield [name, t, vspode, vnode, self.until(system, t)[1]]

    def long(self):
        yield 'Longer runs at a fixed order and precision, with step sizes 2^-j h_max'
        yield ['Name', 'T', 'Order', 'w', 'j', 'Steps', 'Radius', 'OCaml (s)']
        for name, system, order, w, j, t in self.names(LONG):
            out = program([MAIN, 'run', system, str(order), str(w), str(j), t, str(10 ** 9)], self.opt.limit)
            if out is None:
                yield [name, f'{float(Fraction(t)):g}', order, w, j, '--', '--', self.over()]
                continue
            steps, radius, sec = re.findall(r'(\d+) steps, t = [\d.]+, radius (\S+), ([\d.]+)s', out)[-1]
            yield [name, f'{float(Fraction(t)):g}', order, w, j] + ([steps, radius, seconds(float(sec))] if 'no further step' not in out else
                                            ['--', '--', 'not reached'])

    def exact(self):
        yield 'The first component after steps of size 1/64, with precision 2^-k'
        yield ['Name', 'Steps', 'k', 'Cauchy reals (s)', 'Ball reals (s)', 'Ball solver (s)']
        limit = min(self.opt.limit, 60)
        for name in ('EXP', 'RIC', 'OSC'):
            if self.opt.only and name.lower() != self.opt.only.lower():
                continue
            for steps, k in ((1, 2), (1, 4), (2, 2), (20, 10)):
                row = []
                for method in ('cauchy', 'ball', 'solver'):
                    if steps == 20 and method != 'solver':
                        row.append('--')
                        continue
                    out = program([EXACT, name.lower(), method, str(steps), str(k)], limit)
                    row.append(self.over(limit) if out is None else seconds(float(re.search(r'([\d.]+) s$', out.strip())[1])))
                yield [name, steps, k] + row


TABLES = ['runs', 'blowup', 'proofs', 'verified', 'others', 'long', 'exact']


MATH = {'T': '$T$', 'w': '$w$', 'k': '$k$', 'j': '$j$', 'wmax': r'$w_{\max}$', "y'=t^2+y^2": r'$\dot y = t^2+y^2$'}


def latex(x):
    if x in MATH:
        return MATH[x]
    m = re.fullmatch(r'([\d.]+)e([+-]\d+)', str(x))
    return f'${m[1]}\\cdot 10^{{{int(m[2])}}}$' if m else str(x).replace('>', '$>$')


def show(table, opt):
    """prints the rows as soon as they are there"""
    rows = iter(table)
    title, head = next(rows), next(rows)
    lines = [title]
    width = [max(len(h), 10) for h in head]
    if 'Reported' in head:
        width[head.index('Reported')] = 27

    def put(line):
        print(line, flush=True)
        lines.append(line)
    print('\n' + title)
    if opt.latex:
        put(' & '.join(map(latex, head)) + r' \\')
    else:
        put('  '.join(h.ljust(w) if i == 0 else h.rjust(w) for i, (h, w) in enumerate(zip(head, width))))
        put('-' * (sum(width) + 2 * len(width) - 2))
    for r in rows:
        if opt.latex:
            put(' & '.join(map(latex, r)) + r' \\')
        else:
            put('  '.join(str(x).ljust(w) if i == 0 else str(x).rjust(w) for i, (x, w) in enumerate(zip(r, width))))
    return '\n'.join(lines) + '\n'


def main():
    p = argparse.ArgumentParser(usage=__doc__, add_help=False)
    p.add_argument('tables', nargs='*')
    p.add_argument('-h', '--help', action='store_true')
    p.add_argument('--rocq', action='store_true')
    p.add_argument('--latex', action='store_true')
    p.add_argument('--limit', type=float, default=20)
    p.add_argument('--only')
    p.add_argument('--save')
    opt = p.parse_args()
    if opt.help:
        print(__doc__)
        return
    for t in opt.tables:
        if t not in TABLES:
            sys.exit(f'unknown table {t}; the tables are {", ".join(TABLES)}')
    tables = opt.tables or TABLES
    if not os.path.exists(os.path.join(ROOT, 'theories', 'solver', 'streaming.vo')):
        sys.exit('build the library first (make in the repository root)')
    for folder, needed in (('extraction', set(tables) - {'exact'}), ('benchmarks', 'exact' in tables)):
        if needed:
            r = subprocess.run(['make', '-s', '-C', os.path.join(ROOT, folder)])
            if r.returncode:
                sys.exit(f'make -C {folder} failed')
    if opt.save:
        os.makedirs(opt.save, exist_ok=True)
    start = time.time()
    b = Bench(opt)
    for t in tables:
        text = show(getattr(b, t)(), opt)
        if opt.save:
            with open(os.path.join(opt.save, t + '.txt'), 'w') as f:
                f.write(text)
    print(f'\ntotal time {time.time() - start:.0f} s')


if __name__ == '__main__':
    try:
        main()
    except KeyboardInterrupt:
        sys.exit('\nstopped')
