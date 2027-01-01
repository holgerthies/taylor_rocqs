#!/usr/bin/env python3
"""Runs the benchmarks and prints the tables of the paper, and some more.

usage: benchmarks/run.py [TABLE ...] [options]

  trajectories  runs of the solver until a time T, for all test systems
  blowup        how close the runs get to a blow-up time
  proofs        time to check the proofs in blowup.v that a solution exists on [0, T]  (only Rocq)
  fixed         runs at a fixed order and precision
  digits        n digits of constants such as pi, which are solutions at time 1
  methods       small runs and proofs with compute, vm_compute and native_compute  (only Rocq)
  exact         exact runs over the Cauchy reals and the ball reals, and the ball solver  (only Rocq)

Without a TABLE all of them are run.

  --rocq       run also inside Rocq (native_compute), with standard_arithmetic and with fast_arithmetic,
               and check that the results are the same; runs that take far longer than the limit are left out
  --limit S    stop every single run after S seconds (default 20; the paper needs 300),
               in the table exact after at most 60 seconds
  --nmax N     the maximum Taylor order of the runs (default 100; only in the tables trajectories and blowup)
  --only NAME  only the systems with this name, for example --only VDP or --only VDP,RIC
  --latex      print the rows for LaTeX
  --save DIR   also write the results to DIR/results.csv and, as readable tables, to DIR/RESULTS.md;
               results that are already there and were not measured again are kept

Needs the library (make in the repository root), and zarith and ocamlfind for the extracted
programs, which are built if necessary.  The runs are made one after the other, so that they
do not disturb each other; short OCaml runs are repeated, and the average is printed.
Entries -- were not run, >20 were stopped at the limit, and runs that did not reach T are
marked as not reached.  N is the Taylor order in the last attempt, the largest one that was used.
"""
import argparse
import csv
import math
import os
import platform
import re
import signal
import subprocess
import sys
import tempfile
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
MAIN = os.path.join(ROOT, 'extraction', 'main')
STEPS = 100000

# name in the paper, name in testsystems.v, times
TRAJECTORIES = [
    ('EXP', 'exp', ['1', '10', '50', '100']),
    ('VDP', 'vdp', ['1', '10', '20', '40']),
    ('VDP3', 'vdp3', ['1', '5', '10', '20']),
    ('VDP10', 'vdp10', ['1/2', '1', '2', '5']),
    ('LORENZ1', 'lorenz1', ['1/2', '1', '2', '3']),
    ('LORENZ', 'lorenz', ['1/2', '1', '2', '3']),
    ('FIGURE8', 'figure8', ['1/10', '1/2', '1', '2']),
    ('RIC', 'ric', ['1', '3/2']),
    ('OSC', 'osc', ['10', '20', '50']),
    ('CLIN', 'clin', ['1', '10', '20']),
    ('DECAY', 'decay', ['1']),
    ('SQUARE', 'square', ['1']),
    ('LOGISTIC', 'logistic', ['1', '10']),
    ('LV', 'lv', ['2', '10']),
    ('LORENZ2', 'lorenz2', ['1/2', '2']),
    ('VDP2', 'vdp2', ['7']),
    ('LOVO', 'lovo', ['91/25']),
]
# the problems of DETEST
TRAJECTORIES += [(c + str(i), c.lower() + str(i), ['20']) for c in 'ABCDE' for i in range(1, 6)]
# name, system, a time beyond the blow-up, the blow-up time
BLOWUP = [('RIC', 'ric', '15708/10000', math.pi / 2), ("y'=t^2+y^2", 'blow', '20032/10000', 2.0031473594),
          ('COOP', 'coop', '12/10', 1.18138706185643), ('PAINLEVE', 'painleve', '27/10', 2.61557120988244),
          ('WAVES', 'waves', '51/100', 0.50864461857010), ('COLLISION', 'collision', '112/100', math.pi / 8 ** 0.5),
          ('VDPBACK', 'vdpback', '175/100', 1.73010819195414), ('HEATBLOW', 'heatblow', '11/10', 1.07738635664973)]
# name, system, order, precision, j, time
FIXED = [('EXP', 'exp', 40, 100, 0, '50'), ('OSC', 'osc', 40, 260, 4, '100'), ('ROT', 'rot', 40, 220, 3, '100'),
         ('CLIN', 'clin', 40, 220, 3, '100'), ('VDP', 'vdp', 25, 75, 0, '20'), ('VDP', 'vdp', 40, 150, 1, '40'),
         ('LORENZ1', 'lorenz1', 25, 75, 0, '1'), ('BUTTERFLY', 'butterfly', 28, 110, 1, '2'),
         ('VDP2', 'vdp2', 40, 160, 1, '20'), ('VDP2', 'vdp2', 60, 260, 1, '40'), ('VDP3', 'vdp3', 60, 220, 1, '20'),
         ('VDP3', 'vdp3', 90, 370, 1, '40'), ('CVDP1', 'cvdp1', 25, 90, 0, '7'), ('CVDP2', 'cvdp2', 30, 120, 1, '8'),
         ('CVDP3', 'cvdp3', 25, 90, 0, '7'),
         ('LAUB', 'laub', 60, 170, 0, '20'), ('ROBE', 'robe', 40, 200, 0, '1'),
         ('ROBE2', 'robe2', 40, 200, 0, '1/100'), ('ROBE3', 'robe3', 40, 200, 0, '1/100000'), ('C5', 'c5', 14, 50, 0, '20'),
         ('QUAD', 'quad', 72, 180, 0, '5'), ('QUAD2', 'quad2', 72, 180, 0, '5'),
         ('FIGURE8', 'figure8', 30, 100, 0, '63259/10000')]

# name, constant in extraction/systems.v
CONSTANTS = [('e', 'exp'), ('pi', 'pi'), ('i^i', 'ipower'), ('ln(2)', 'ln2'), ('sqrt(2)', 'sqrt2'), ('Omega', 'omega'), ('Catalan', 'catalan')]
DIGITS = [10, 20, 50, 100, 200]
# the columns of the runs inside Rocq: the arithmetic, and about how many times longer than in OCaml a run takes at least
ROCQ = {'Rocq Stdlib (s)': ('standard_arithmetic', 200), 'Rocq Bignums (s)': ('fast_arithmetic', 3)}
# small runs and proofs for the comparison of compute, vm_compute and native_compute: name, system, times
METHODS = [('run', 'EXP', 'exp', ['1']), ('run', 'RIC', 'ric', ['1']), ('run', 'VDP', 'vdp', ['1']), ('run', 'LV', 'lv', ['2']),
           ('proof', 'RIC', 'ric', ['1/2', '1', '3/2'])]
# the exact runs: name, system
EXACT = [('EXP', 'exp'), ('RIC', 'ric'), ('OSC', 'osc')]
IMPORTS = '''From Stdlib Require Import ZArith QArith List.
Require Import tuple polyivp complex ball ballreals coefficients ballsolver real_solver complexball complex_solver streaming output testsystems {}.
'''


def program(cmd, limit):
    """the output of a program, or None if it was stopped at the limit"""
    # long runs need a large stack
    cmd = ['sh', '-c', 'ulimit -s $(ulimit -H -s); exec "$@"', 'sh'] + cmd
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True)
    try:
        out, err = p.communicate(timeout=limit)
    except subprocess.TimeoutExpired:
        return None
    finally:
        if p.returncode is None:  # rocq starts another process, which has to be stopped too
            os.killpg(p.pid, signal.SIGKILL)
            p.communicate()
    if p.returncode:
        sys.exit(f'{" ".join(cmd)} failed:\n{out[-2000:]}{err[-2000:]}')
    return out + err


def seconds(t):
    """at least two significant digits"""
    return f'{t:.{max(1, 1 - math.floor(math.log10(t)))}f}' if t > 0 else '0'


def rocq_seconds(out):
    """the time printed by Time"""
    return float(re.search(r'Finished transaction in ([\d.]+) secs', out)[1])


def rocq(src, arithmetic, limit):
    """compiles src with the arithmetic: the output, or None if it was stopped at the limit"""
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, 'bench.v')
        with open(path, 'w') as f:
            f.write(IMPORTS.format('intballs' if arithmetic == 'standard_arithmetic' else arithmetic) + f'#[local] Existing Instance {arithmetic}.\n'
                    # the first native_compute also loads the libraries, which is not timed
                    + 'Definition load := Eval native_compute in 0%nat.\n' + src)
        return program(['rocq', 'c', '-w', 'none', '-R', os.path.join(ROOT, 'theories'), 'TR', '-R', os.path.join(ROOT, 'bignums'), 'TRBignums', '-R', HERE, 'TRBenchmarks', path], limit)


def data(system):
    cx = system in ('clin', 'rot')
    return f'Definition D := prepare (E := {"@cx BRealConstructive" if cx else "BR"}) {system}_ivp.\n', 'icball' if cx else 'iball'


def integers(out):
    """the integers in the value printed by Eval"""
    val = re.search(r'=\s*([\s\S]*?)\n\s*: ', out)[1]
    return [int(x) for x in re.findall(r'-?\d+', re.sub(r'%\w+', '', val))]


def last_order(w, nmax):
    """the Taylor order at precision w, as order in ballsolver.v"""
    return min(-(-2 * w // 5), nmax)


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
                r = dict(attempts=int(a), w=int(w), order=last_order(int(w), order), steps=int(k), time=Fraction(int(tn), int(td)), balls=b,
                         radius=max(b[1::2]) / 2 ** int(w), sec=float(sec))
            self.done[key] = r
        return self.done[key]

    def until(self, system, t, nmax=None):
        """the run until T with wmax = 1000, and its time or why there is none"""
        r = self.ocaml(system, nmax or self.opt.nmax, t, 1000)
        if r is None:
            return None, self.over()
        if r['time'] < Fraction(t):
            return None, 'not reached'
        return r, seconds(r['sec'])

    def inside(self, sec, src, expected, what):
        """the entries for the runs of src inside Rocq, given the seconds in OCaml, checked against the
        integers expected"""
        for arithmetic, factor in ROCQ.values():
            if not self.opt.rocq or sec is None or sec * factor > self.opt.limit:
                yield '--'
                continue
            out = rocq(src, arithmetic, self.opt.limit)
            if out and expected and integers(out) != expected:
                sys.exit(f'{what}: the results of Rocq and OCaml are different')
            yield seconds(rocq_seconds(out)) if out else self.over()

    def endpoint(self, system, order, t, wmax):
        """the entries for a run of choose_steps inside Rocq"""
        r = self.ocaml(system, order, t, wmax)
        q = Fraction(t)
        D, balls = data(system)
        return self.inside(r and r['sec'], D + f'''Time Eval native_compute in (let '(a, w, k, t, l) := endpoint_row (Bt := {balls}) D ({q.numerator} # {q.denominator}) {order} (Z.to_nat {STEPS}) {wmax}
  in (a, w, k, Qnum t, Qden t, l)).
''', r and [r['attempts'], r['w'], r['steps'], r['time'].numerator, r['time'].denominator] + r['balls'], f'{system} until {t}')

    def over(self, limit=None):
        return f'>{limit or self.opt.limit:g}'

    def wanted(self, name):
        return not self.opt.only or name.lower() in self.opt.only.lower().split(',')

    def names(self, rows):
        return [r for r in rows if self.wanted(r[0])]

    # the tables: a title, the heads of the columns, and the rows
    def trajectories(self):
        yield f'Runs of the solver until time T, with Nmax = {self.opt.nmax} and wmax = 1000'
        yield ['Name', 'T', 'Attempts', 'w', 'N', 'Steps', 'Radius', *ROCQ, 'OCaml (s)']
        for name, system, times in self.names(TRAJECTORIES):
            for t in times:
                r, sec = self.until(system, t)
                q = self.endpoint(system, self.opt.nmax, t, 1000)
                yield [name, t, r['attempts'], r['w'], r['order'], r['steps'], f'{r["radius"]:.1e}', *q, sec] if r else \
                    [name, t, '--', '--', '--', '--', '--', *q, sec]

    def blowup(self):
        yield f'Lower bounds on the blow-up time, with Nmax = {self.opt.nmax}'
        yield ['Equation', 'wmax', 'Attempts', 'N', 'Steps', 'Time reached', 'Distance', *ROCQ, 'OCaml (s)']
        for name, system, t, end in self.names(BLOWUP):
            for wmax in (28, 32, 36, 44, 60) if name == 'PAINLEVE' else (28, 36, 44, 60):
                r = self.ocaml(system, self.opt.nmax, t, wmax)
                q = self.endpoint(system, self.opt.nmax, t, wmax)
                yield [name, wmax, r['attempts'], r['order'], r['steps'], f'{math.floor(r["time"] * 10**8) / 10**8:.8f}',
                       f'{end - float(r["time"]):.1e}', *q, seconds(r['sec'])] if r else [name, wmax, '--', '--', '--', '--', '--', *q, self.over()]

    def proofs(self):
        yield 'Time to check the proofs in blowup.v that the solution exists on [0, T]'
        yield ['Equation', 'T', 'Attempts', 'w', 'N', 'Steps', *ROCQ]
        text = open(os.path.join(HERE, 'blowup.v')).read()
        head = text[text.index('From Stdlib'):text.index('(* y\' = 1 + y^2')]
        for thm in re.findall(r'Theorem [\s\S]*?Qed\.', text):
            system, n, d = re.search(r'(?:apply \((\w+)_exists|prepare (\w+)_ivp\)) \((\d+) # (\d+)\)', thm).group(1, 3, 4)
            system = system or re.search(r'prepare (\w+)_ivp', thm)[1]
            name = {s: n for n, s, *_ in BLOWUP}[system]
            if not self.wanted(name):
                continue
            t = Fraction(int(n), int(d))
            r, _ = self.until(system, str(t), 100)
            sec = []
            for arithmetic, _ in ROCQ.values():
                out = self.opt.rocq and rocq(head + thm + '\n', arithmetic, self.opt.limit)
                sec.append(seconds(rocq_seconds(out)) if out else self.over() if self.opt.rocq else '--')
            yield [name, f'{float(t):g}'] + ([r['attempts'], r['w'], r['order'], r['steps']] if r else ['--'] * 4) + sec

    def fixed(self):
        yield 'Runs at a fixed order and precision, with step sizes 2^-j h_max'
        yield ['Name', 'T', 'Order', 'w', 'j', 'Steps', 'Radius', *ROCQ, 'OCaml (s)']
        for name, system, order, w, j, t in self.names(FIXED):
            out = program([MAIN, 'run', system, str(order), str(w), str(j), t, str(10 ** 9)], self.opt.limit)
            row = [name, f'{float(Fraction(t)):g}', order, w, j]
            if out is None or 'no further step' in out:
                yield row + ['--'] * 4 + [self.over() if out is None else 'not reached']
                continue
            steps, radius, sec = re.findall(r'(\d+) steps, t = [\d.]+, radius (\S+), ([\d.]+)s', out)[-1]
            # the last line of numbers has the time and the values at the end, in binary
            last = [x for x in out.split('\n') if re.fullmatch(r'[-01 ]+', x)][-1]
            D, balls = data(system)
            q = self.inside(float(sec), D + f'''Time Eval native_compute in (let S := make_solver (Bt := {balls}) D {order} {w} {j} in
  match iter S (Z.to_nat {steps}) (init S) with Some (_, y) => row S y | None => nil end).
''', [int(x, 2) for x in last.split()[2:]], f'{system} at precision {w}')
            yield row + [steps, radius, *q, seconds(float(sec))]

    def digits(self):
        yield 'Digits of constants, computed as the solution at time 1'
        yield ['Name', 'Digits', *ROCQ, 'OCaml (s)']
        for name, system in self.names(CONSTANTS):
            inside = {a: self.opt.rocq for a, _ in ROCQ.values()}  # until the first run that is stopped at the limit
            for n in DIGITS:
                out = program([MAIN, 'digits', system, str(n)], self.opt.limit)
                q = []
                for a in inside:
                    if not inside[a]:
                        q.append('--')
                        continue
                    r = rocq(f'''Definition c : BR := nth 0 (snd (endpoint_at (prepare (E := BR) {system}_ivp) 1 100 (Z.to_nat {STEPS}) 1000)) czero.
Time Eval native_compute in (let '(a, b) := digits {n} c in (Qnum a, Qnum b)).
''', a, self.opt.limit)
                    inside[a] = r is not None
                    if r and out and ' '.join(map(str, integers(r))) != re.search(r'= (.*)', out)[1]:
                        sys.exit(f'{n} digits of {name}: the results of Rocq and OCaml are different')
                    q.append(seconds(rocq_seconds(r)) if r else self.over())
                yield [name, n, *q, seconds(float(re.search(r': ([\d.]+)s', out)[1])) if out else self.over()]

    def methods(self):
        yield 'Small runs and proofs with compute, vm_compute and native_compute, with the integers of the standard library'
        casts = {'compute': 'exact_no_check', 'vm_compute': 'vm_cast_no_check', 'native_compute': 'native_cast_no_check'}
        yield ['Name', 'Kind', 'T', 'Steps', *(f'{m} (s)' for m in casts)]
        text = open(os.path.join(HERE, 'blowup.v')).read()
        head = text[text.index('From Stdlib'):text.index('(* y\' = 1 + y^2')]
        for kind, name, system, times in METHODS:
            for t in times if self.wanted(name) else []:
                r, q, sec = self.ocaml(system, 100, t, 1000), Fraction(t), []
                T = f'({q.numerator} # {q.denominator})'
                for m, cast in casts.items():
                    if kind == 'run':
                        src = data(system)[0] + f'''Time Eval {m} in (let '(a, w, k, t, l) := endpoint_row (Bt := iball) D {T} 100 1000%nat 1000 in (a, w, k, Qnum t, Qden t, l)).
'''
                    else:
                        src = head + f'''Theorem t : {{ y : BR -> BR & ivp_solution (fun y => 1 + y * y) 0 0 (inject_Q {T}) y }}.
Proof. apply ({system}_exists {T} 100 1000 1000). {cast} (eq_refl true). Time Qed.
'''
                    out = self.opt.rocq and rocq(src, 'standard_arithmetic', self.opt.limit)
                    if out and kind == 'run' and integers(out) != [r['attempts'], r['w'], r['steps'], r['time'].numerator, r['time'].denominator] + r['balls']:
                        sys.exit(f'{system} until {t} with {m}: the results of Rocq and OCaml are different')
                    sec.append(seconds(rocq_seconds(out)) if out else self.over() if self.opt.rocq else '--')
                yield [name, kind, t, r['steps'], *sec]

    def exact(self):
        yield 'The first component after steps of size 1/64, with precision 2^-k  (seconds inside Rocq)'
        yield ['Name', 'Steps', 'k', 'Cauchy reals (s)', 'Ball reals (s)', 'Ball solver (s)']
        for name, system in self.names(EXACT):
            for steps, k in ((1, 2), (1, 10), (2, 2), (20, 10)):
                yield [name, steps, k] + [self.exact_entry(method, system, steps, k) if steps < 20 or method == 'solver' else '--'
                                          for method in ('cauchy', 'ball', 'solver')]

    def exact_entry(self, method, system, steps, k, repeat=1):
        """the time of a run of exact.v; short ones are repeated 100 times, and the average is taken"""
        if not self.opt.rocq:
            return '--'
        limit = min(self.opt.limit, 60)
        if not os.path.exists(os.path.join(HERE, 'cauchyreals.vo')):
            subprocess.run(['rocq', 'c', '-w', 'none', '-R', HERE, 'TRBenchmarks', os.path.join(HERE, 'cauchyreals.v')], check=True)
        value = f'{method}_approx {system}_ivp {steps} {k}'
        floor = 'Qround.Qfloor (q * (2 ^ 20 # 1))'
        value = f'match {value} with Some q => {floor} | None => (-1)%Z end' if method == 'solver' else f'(let q := {value} in {floor})'
        out = rocq(open(os.path.join(HERE, 'exact.v')).read() +
                   f'\nTime Eval vm_compute in (last (map (fun _ : unit => {value}) (repeat tt {repeat})) 0%Z).\n', 'standard_arithmetic', limit)
        if out is None:
            return self.over(limit)
        sec = rocq_seconds(out)
        return self.exact_entry(method, system, steps, k, 100) if sec < 0.1 and repeat == 1 else seconds(sec / repeat)


TABLES = ['trajectories', 'blowup', 'proofs', 'fixed', 'digits', 'methods', 'exact']


MATH = {'T': '$T$', 'w': '$w$', 'N': '$N$', 'k': '$k$', 'j': '$j$', 'wmax': r'$w_{\max}$', "y'=t^2+y^2": r'$\dot y = t^2+y^2$'}


def latex(x):
    if x in MATH:
        return MATH[x]
    m = re.fullmatch(r'([\d.]+)e([+-]\d+)', str(x))
    return f'${m[1]}\\cdot 10^{{{int(m[2])}}}$' if m else str(x).replace('>', '$>$')


def show(name, table, opt):
    """prints the rows as soon as they are there, and returns them for save"""
    rows = iter(table)
    title, head = next(rows), next(rows)
    width = [max(len(h), 10) for h in head]
    print('\n' + title)
    if opt.latex:
        print(' & '.join(map(latex, head)) + r' \\')
    else:
        print('  '.join(h.ljust(w) if i == 0 else h.rjust(w) for i, (h, w) in enumerate(zip(head, width))))
        print('-' * (sum(width) + 2 * len(width) - 2))
    result = []
    for r in rows:
        if opt.latex:
            print(' & '.join(map(latex, r)) + r' \\', flush=True)
        else:
            print('  '.join(str(x).ljust(w) if i == 0 else str(x).rjust(w) for i, (x, w) in enumerate(zip(r, width))), flush=True)
        # the parameters that are the same for the whole table
        fixed = {} if name in ('fixed', 'exact') else {'Nmax': 100, 'wmax': 1000} if name == 'digits' else {'Nmax': 100 if name in ('proofs', 'methods') else opt.nmax, 'wmax': 1000}
        problem = {} if name == 'digits' else {'Problem': PROBLEM[r[0]]}
        result.append({'Table': name, **problem, **fixed, **{COLUMN.get(h, h): str(x) for h, x in zip(head, r) if x != '--'}})
    return result


# the equation that is solved, by which the results are sorted
PROBLEMS = {
    'Bessel equation': 'E1', 'Complex linear system': 'CLIN', 'Collision with the sun': 'COLLISION', 'Cooperating populations': 'COOP', 'Cubic decay': 'A2', 'Curve on a torus': 'B4', 'Duffing equation': 'E3',
    'Exponential function': 'EXP DECAY A1', 'Falling body': 'E4', 'Growth with rate cos t': 'A3', 'Heat equation': 'C3 C4',
    'Laub-Loomis model': 'LAUB', 'Linear chemical reaction': 'B2', 'Linear oscillator': 'OSC ROT', 'Logistic equation': 'LOGISTIC A4',
    'Heat equation with source': 'HEATBLOW',
    'Interacting waves (three)': 'WAVES', 'Lorenz system': 'LORENZ LORENZ1 LORENZ2 BUTTERFLY', 'Lotka-Volterra system': 'LV LOVO B1', 'Constants': 'e pi i^i ln(2) sqrt(2) Omega Catalan', 'Nonlinear chemical reaction': 'B3',
    'Painleve equation (first)': 'PAINLEVE', 'Planets (five)': 'C5', 'Pursuit curve': 'E5', 'Quadratic decay': 'SQUARE', 'Quadrotor': 'QUAD QUAD2', 'Radioactive decay chain': 'C1 C2',
    "Riccati equation y'=t^2+y^2": "y'=t^2+y^2", 'Rigid body': 'B5', 'Robertson reaction': 'ROBE ROBE2 ROBE3', 'Spiral curve': 'A5',
    'Tangent': 'RIC', 'Three bodies (figure eight)': 'FIGURE8', 'Two-body orbit': 'D1 D2 D3 D4 D5', 'Van der Pol oscillator': 'VDP VDP2 VDP3 VDP10 E2 VDPBACK',
    'Van der Pol oscillators (coupled)': 'CVDP1 CVDP2 CVDP3'}
PROBLEM = {name: problem for problem, names in PROBLEMS.items() for name in names.split()}
ORDER = sorted(PROBLEM, key=lambda n: PROBLEM[n].lower())  # stable: the order within a problem stays

# the columns of results.csv, and the heads of the tables that have another name there
COLUMNS = ['Table', 'Problem', 'Name', 'Kind', 'T', 'Nmax', 'wmax', 'Attempts', 'w', 'N', 'j', 'Digits', 'Steps', 'k', 'Time reached', 'Distance', 'Radius',
           *ROCQ, 'OCaml (s)', 'compute (s)', 'vm_compute (s)', 'native_compute (s)',
           'Cauchy reals (s)', 'Ball reals (s)', 'Ball solver (s)']
COLUMN = {'Equation': 'Name', 'Order': 'N'}
# the explanations in RESULTS.md
ABOUT = {
    'trajectories': ('Runs until a time T', 'The solver searches for the parameters until it reaches T.'),
    'blowup': ('Lower bounds on the blow-up time', 'The target time is beyond the blow-up, so that the runs stop when the precision wmax is not enough anymore. '
               'Distance is the distance of the time reached to the blow-up time.'),
    'proofs': ('Proofs of lower bounds on the blow-up time', 'Time to check the proofs in [blowup.v](../blowup.v) that the solution exists on [0, T].'),
    'fixed': ('Runs with fixed parameters', 'The order N, the precision w and the step sizes 2^-j h_max are fixed.'),
    'digits': ('Digits of constants', 'Each constant is the solution of an initial value problem at time 1. The time is that for an interval with n decimal digits that contains it.'),
    'methods': ('Comparison of compute, vm_compute and native_compute', 'All with `standard_arithmetic`. `compute` needs neither the virtual machine nor a compiler. '
                'The proofs show that the solution exists on [0, T]; in the first column the kernel checks them with its basic evaluation, as with `exact_no_check (eq_refl true)`.'),
    'exact': ('Exact runs over the constructive reals', 'The first component after steps of size 1/64, with precision 2^-k, over the Cauchy reals and the ball reals, '
              'and with the ball solver. All times are inside Rocq with `vm_compute`; >60 means that the run was stopped after 60 seconds.')}


def environment():
    def first(*cmd):
        try:
            return subprocess.run(cmd, capture_output=True, text=True).stdout.split('\n')[0].strip()
        except OSError:
            return ''
    cpu = first('sysctl', '-n', 'machdep.cpu.brand_string') or platform.processor() or platform.machine()
    return f'{cpu}, Rocq {first("rocq", "--print-version").split(" ")[0]}, OCaml {first("ocamlfind", "ocamlopt", "-version")}'


def save(folder, new):
    """writes results.csv and RESULTS.md; a result replaces the ones of the same table and system"""
    os.makedirs(folder, exist_ok=True)
    path = os.path.join(folder, 'results.csv')
    old = []
    if os.path.exists(path):
        with open(path, newline='') as f:
            old = [{h: x for h, x in r.items() if x} for r in csv.DictReader(f)]
    measured = {(r['Table'], r['Name']) for r in new}
    rows = [r for r in old if (r['Table'], r['Name']) not in measured] + new
    rows.sort(key=lambda r: (TABLES.index(r['Table']), ORDER.index(r['Name'])))
    with open(path, 'w', newline='') as f:
        out = csv.DictWriter(f, COLUMNS, lineterminator='\n')
        out.writeheader()
        out.writerows(rows)
    with open(os.path.join(folder, 'RESULTS.md'), 'w') as f:
        f.write(f"""# Benchmark results

Written by [run.py](../run.py), together with the same data in [results.csv](results.csv).
Measured on {environment()}.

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
""")
        for t in TABLES:
            part = [r for r in rows if r['Table'] == t]
            if not part:
                continue
            cols = [c for c in COLUMNS[1:] if any(c in r for r in part)]
            # Nmax and wmax are written above the table if they are the same in all rows
            same = [c for c in ('Nmax', 'wmax') if c in cols and len({r.get(c) for r in part}) == 1]
            cols = [c for c in cols if c not in same]
            above = ' All runs have ' + ' and '.join(f'{c} = {part[0][c]}' for c in same) + '.' if same else ''
            f.write(f'\n## {ABOUT[t][0]}\n\n{ABOUT[t][1]}{above}\n\n')
            f.write('| ' + ' | '.join(cols) + ' |\n|' + '|'.join('---' if c in ('Problem', 'Name', 'Kind') else '---:' for c in cols) + '|\n')
            for r in part:
                f.write('| ' + ' | '.join(str(r.get(c, '')) for c in cols) + ' |\n')


def main():
    p = argparse.ArgumentParser(usage=__doc__, add_help=False)
    p.add_argument('tables', nargs='*')
    p.add_argument('-h', '--help', action='store_true')
    p.add_argument('--rocq', action='store_true')
    p.add_argument('--latex', action='store_true')
    p.add_argument('--limit', type=float, default=20)
    p.add_argument('--nmax', type=int, default=100)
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
    if opt.rocq and not os.path.exists(os.path.join(ROOT, 'bignums', 'fast_arithmetic.vo')):
        sys.exit('build bignums/ first, see the README')
    if subprocess.run(['make', '-s', '-C', os.path.join(ROOT, 'extraction')]).returncode:
        sys.exit('make -C extraction failed')
    start = time.time()
    b = Bench(opt)
    for t in tables:
        rows = show(t, getattr(b, t)(), opt)
        if opt.save:
            save(opt.save, rows)
    print(f'\ntotal time {time.time() - start:.0f} s')


if __name__ == '__main__':
    try:
        main()
    except KeyboardInterrupt:
        sys.exit('\nstopped')
