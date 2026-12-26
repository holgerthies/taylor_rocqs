#!/usr/bin/env python3
"""Draw a solution computed by the ball solver.  Called by the tactic plot (plotting.v).

usage: plot.py FILE              opens a window (in a process of its own) and deletes FILE
       plot.py FILE -o OUT.png   writes the picture
       --phase                   only the phase space, large and colored by time
       --steps                   the solution, the radii of the balls and the step sizes
       --ymax 30                 with --steps: cut off the solution at this value
       --shift 0,0,27            adds these numbers to the components (for a shifted system)

FILE holds integers in binary, one row per line.  First row: w and the number of real parts
of a component (1 real, 2 complex), and optionally k if only every k-th point of the run is
in the file.  Then a row for each computed point: numerator and
denominator of the time, and for each part of each component the midpoint, the radius and
the midpoint of the derivative, in units 2^-w.

For a solution in complex time (paths in plotting.v), the first row is w and 0, and a row
begins with the number of the path and the numerators and denominators of the real and the
imaginary part of the time.

The points and their radii are the computed balls.  The curve between two points is the
cubic with the values and derivatives of the midpoints; it is not an enclosure.
"""
import argparse
import os
import subprocess
import sys

try:
    import numpy as np
    import matplotlib
except ImportError as e:
    sys.exit(f'{sys.executable}: {e} (SetPlotPython "path" chooses another python3)')

INK, MUTED, GRID = '#191919', '#666666', '#e4e4e4'
COLORS = ['#257de0', '#f47230', '#00b894', '#f2a600', '#ee7fac', '#008a17', '#6a4ce2', '#ec4647']
FINE = 24       # points drawn per step


class Solution:
    """t[i], and mid, rad, der [i, component, part]"""

    def __init__(self, path, shift=None):
        rows = [[int(x, 2) for x in line.split()] for line in open(path)]
        (w, self.parts, *k), rows = rows[0], rows[1:]
        self.every = k[0] if k else 1
        if len(rows) > 1 and rows[-1] == rows[-2]:     # the last point can be written twice
            rows.pop()
        scale = 1 << w
        self.t = np.array([r[0] / r[1] for r in rows])
        vals = np.array([[x / scale for x in r[2:]] for r in rows]).reshape(len(rows), -1, self.parts, 3)
        self.mid, self.rad, self.der = vals[..., 0], vals[..., 1], vals[..., 2]
        self.dim = vals.shape[1]
        if shift:
            self.mid[:, :len(shift), 0] += shift
        self.prec = w

    def curve(self):
        """times and midpoints of the cubic curve through the points"""
        t, y, v = self.t, self.mid, self.der
        if len(t) < 2:
            return t, y
        s = np.linspace(0, 1, FINE, endpoint=False)[None, :, None, None]
        h = np.diff(t)[:, None, None, None]
        y0, y1, v0, v1 = y[:-1, None], y[1:, None], v[:-1, None] * h, v[1:, None] * h
        c = (y0 * (1 + 2 * s) * (1 - s) ** 2 + v0 * s * (1 - s) ** 2
             + y1 * s ** 2 * (3 - 2 * s) + v1 * s ** 2 * (s - 1))
        tt = (t[:-1, None] + np.diff(t)[:, None] * s[0, :, 0, 0]).ravel()
        return np.append(tt, t[-1]), np.concatenate([c.reshape(-1, *y.shape[1:]), y[-1:]])


class Paths:
    """for each path: complex times t[i], midpoints y[i, component] and derivatives v[i, component]"""

    def __init__(self, path):
        rows = [[int(x, 2) for x in line.split()] for line in open(path)]
        self.prec, rows = rows[0][0], rows[1:]
        self.paths, self.rad = [], 0
        for i in sorted({r[0] for r in rows}):
            rs = [r for r in rows if r[0] == i]
            t = np.array([complex(r[1] / r[2], r[3] / r[4]) for r in rs])
            vals = np.array([[x / (1 << self.prec) for x in r[5:]] for r in rs]).reshape(len(rs), -1, 2, 3)
            self.rad = max(self.rad, vals[..., 1].max())
            z = vals[:, :, 0] + 1j * vals[:, :, 1]
            self.paths.append((t, z[..., 0], z[..., 2]))
        self.t = max((p[0] for p in self.paths), key=len)
        self.dim = self.paths[0][1].shape[1]


def name(j, dim):
    return '$y$' if dim == 1 else f'$y_{{{j + 1}}}$'


def style(ax, title, xlabel, ylabel):
    ax.set_title(title, loc='left', fontsize=11, color=INK)
    ax.set_xlabel(xlabel)
    ax.set_ylabel(ylabel)
    if ax.name != '3d':
        ax.grid(color=GRID, lw=0.8)
        ax.set_axisbelow(True)
        ax.spines[['top', 'right']].set_visible(False)


def legend(ax, handles=None, **kw):
    handles = handles or ax.get_legend_handles_labels()[0]
    if len(handles) > 1:
        ax.legend(handles=handles, frameon=False, fontsize=9, labelcolor=INK, loc='upper left',
                  bbox_to_anchor=(1, 1), borderaxespad=0, handlelength=1.8, **kw)


def color(j):
    return COLORS[j] if j < len(COLORS) else MUTED


def draw_time(ax, s, tt, yy):
    """all components against time; for complex values the real part solid, the imaginary part dashed"""
    for j in range(s.dim):
        for q in range(s.parts):
            lab = name(j, s.dim)
            if s.parts == 2:
                lab = ('Re ', 'Im ')[q] + lab
            m, r = s.mid[:, j, q], s.rad[:, j, q]
            ax.plot(tt, yy[:, j, q], color=color(j), lw=1.8, ls='-' if q == 0 else (0, (4, 2)), label=lab)
            ax.fill_between(s.t, m - r, m + r, color=color(j), alpha=0.2, lw=0)
            if len(s.t) <= 60:
                ax.plot(s.t, m, 'o', color=color(j), ms=3.5, mec='white', mew=0.5)
    style(ax, 'Solution', '$t$', '')
    legend(ax)


def ends(ax, *xyz, c):
    """start (hollow) and end (filled) of a curve"""
    ax.plot(*[x[:1] for x in xyz], 'o', color='white', mec=c, mew=1.8, ms=7, zorder=5)
    ax.plot(*[x[-1:] for x in xyz], 'o', color=c, mec='white', mew=1, ms=7, zorder=5)


def draw_plane(ax, s, yy):
    """complex values: every component as a curve in the complex plane"""
    from matplotlib.lines import Line2D
    ax.axhline(0, color=MUTED, lw=0.6)
    ax.axvline(0, color=MUTED, lw=0.6)
    for j in range(s.dim):
        ax.plot(yy[:, j, 0], yy[:, j, 1], color=color(j), lw=1.8)
        ends(ax, yy[:, j, 0], yy[:, j, 1], c=color(j))
    style(ax, 'Complex plane', 'Re', 'Im')
    ax.set_aspect('equal', adjustable='datalim')
    legend(ax, [Line2D([], [], color=color(j), lw=1.8, label=name(j, s.dim)) for j in range(s.dim)] +
           [Line2D([], [], ls='', marker='o', color='white', mec=INK, mew=1.5, label='start'),
            Line2D([], [], ls='', marker='o', color=INK, label='end')])


def draw_phase(ax, s, yy):
    """real values: the first two or three components against each other"""
    xyz = [yy[:, j, 0] for j in range(3 if ax.name == '3d' else 2)]
    ax.plot(*xyz, color=COLORS[0], lw=1 if ax.name == '3d' else 1.8)
    ends(ax, *xyz, c=COLORS[0])
    style(ax, 'Phase space', name(0, s.dim), name(1, s.dim))
    if ax.name == '3d':
        axes3d(ax, name(2, s.dim))


def draw_radius(ax, s):
    for j in range(s.dim):
        r = s.rad[:, j].max(axis=1)
        ax.semilogy(s.t, np.where(r > 0, r, np.nan), color=color(j), lw=1.8, label=name(j, s.dim))
    style(ax, 'Radius of the balls', '$t$', '')
    legend(ax)


def draw_steps(ax, s):
    if len(s.t) > 1:
        ax.stairs(np.diff(s.t) / s.every, s.t, color=MUTED, lw=1.8, baseline=None)
        ax.set_yscale('log', base=2)
    style(ax, 'Step size', '$t$', '')


def caption(s):
    n = len(s.t) - 1
    drawn = f'{n} step{"s" * (n != 1)}' if s.every == 1 else f'every {s.every}th step drawn'
    return f'until $t = {s.t[-1]:.6g}$,  {drawn},  precision {s.prec} bits,  largest radius {s.rad.max():.1e}'


def phase_picture(s):
    """the first two or three components against each other, colored by time"""
    import matplotlib.pyplot as plt
    from matplotlib.collections import LineCollection
    from matplotlib.colors import LinearSegmentedColormap
    if s.parts != 1 or s.dim < 2:
        sys.exit('--phase needs a real solution with at least two components')
    tt, yy = s.curve()
    k = max(1, len(tt) // 40000)
    tt, yy = tt[::k], yy[::k, :, 0]
    n = min(s.dim, 3)
    pts = yy[:, :n]
    fig = plt.figure(figsize=(10, 8), layout='constrained')
    ax = fig.add_subplot(**({'projection': '3d'} if n == 3 else {}))
    cmap = LinearSegmentedColormap.from_list('time', ['#a9cdf5', '#257de0', '#0a2a52'])
    if n == 3:
        from mpl_toolkits.mplot3d.art3d import Line3DCollection as Lines
    else:
        Lines = LineCollection
    lines = Lines(np.stack([pts[:-1], pts[1:]], axis=1), cmap=cmap, lw=1.6, capstyle='round')
    lines.set_array(tt[:-1])
    (ax.add_collection3d if n == 3 else ax.add_collection)(lines)
    lo, hi = pts.min(0), pts.max(0)
    for f, a, b in zip(('set_xlim', 'set_ylim', 'set_zlim'), lo - 0.04 * (hi - lo), hi + 0.04 * (hi - lo)):
        getattr(ax, f)(a, b)
    ends(ax, *pts.T, c='#0a2a52')
    style(ax, '', name(0, s.dim), name(1, s.dim))
    if n == 3:
        axes3d(ax, name(2, s.dim))
        ax.view_init(elev=14, azim=-52)
        ax.set_box_aspect((1, 1, 0.9), zoom=1.05)
    fig.colorbar(lines, ax=ax, shrink=0.5, pad=0.1, label='$t$').outline.set_visible(False)
    fig.suptitle(caption(s), fontsize=10, color=MUTED, x=0.01, ha='left')
    return fig


def axes3d(ax, zlabel):
    ax.set_zlabel(zlabel)
    for a in (ax.xaxis, ax.yaxis, ax.zaxis):
        a.set_pane_color((1, 1, 1, 0))
        a._axinfo['grid'].update(color=GRID)


def set_style():
    import matplotlib.pyplot as plt
    plt.rcParams.update({'text.color': INK, 'axes.edgecolor': MUTED, 'axes.labelcolor': MUTED,
                         'xtick.color': MUTED, 'ytick.color': MUTED, 'xtick.labelsize': 9, 'ytick.labelsize': 9,
                         'axes.linewidth': 0.8, 'mathtext.fontset': 'cm'})


def picture(s):
    import matplotlib.pyplot as plt
    plane = s.parts == 2 or s.dim > 1
    fig = plt.figure(figsize=(12, 5) if plane else (8, 5), layout='constrained')
    grid = fig.add_gridspec(1, 2 if plane else 1, wspace=0.05)
    tt, yy = s.curve()
    draw_time(fig.add_subplot(grid[0]), s, tt, yy)
    if s.parts == 2:
        draw_plane(fig.add_subplot(grid[1]), s, yy)
    elif s.dim > 1:
        draw_phase(fig.add_subplot(grid[1], **({'projection': '3d'} if s.dim > 2 else {})), s, yy)
    fig.suptitle(caption(s), fontsize=10, color=MUTED, x=0.01, ha='left')
    return fig


def steps_picture(s, ymax=None):
    """the solution, the radii of the balls and the step sizes against time"""
    import matplotlib.pyplot as plt
    fig, ax = plt.subplots(1, 3, figsize=(12, 4), layout='constrained')
    draw_time(ax[0], s, *s.curve())
    if ymax:
        ax[0].set_ylim(-0.03 * ymax, ymax)
    draw_radius(ax[1], s)
    draw_steps(ax[2], s)
    fig.suptitle(caption(s), fontsize=10, color=MUTED, x=0.01, ha='left')
    return fig


def paths_picture(s):
    """the paths in the complex plane and the components of the solution along them"""
    import matplotlib.pyplot as plt
    fig, axes = plt.subplots(1, s.dim + 1, figsize=(5 * (s.dim + 1), 4.8), layout='constrained')
    for ax in axes:
        ax.axhline(0, color=MUTED, lw=0.6)
        ax.axvline(0, color=MUTED, lw=0.6)
    u = np.linspace(0, 1, FINE, endpoint=False)[None, :, None]
    for i, (t, y, v) in enumerate(s.paths):
        h = np.diff(t)
        turn = 1 + np.flatnonzero(np.abs(np.diff(h)) > 1e-9)      # the direction changes
        h = h[:, None, None]
        y0, y1, v0, v1 = y[:-1, None], y[1:, None], v[:-1, None] * h, v[1:, None] * h
        c = (y0 * (1 + 2 * u) * (1 - u) ** 2 + v0 * u * (1 - u) ** 2 + y1 * u ** 2 * (3 - 2 * u) + v1 * u ** 2 * (u - 1))
        yy = np.concatenate([c.reshape(-1, s.dim), y[-1:]])
        for ax, line, pts in [(axes[0], t, t)] + [(axes[j + 1], yy[:, j], y[:, j]) for j in range(s.dim)]:
            ax.plot(line.real, line.imag, color=color(i), lw=1.8, label=f'path {i + 1}')
            ax.plot(pts[turn].real, pts[turn].imag, 's', color=color(i), mec='white', mew=1, ms=7, zorder=5)
            ends(ax, line.real, line.imag, c=color(i))
    style(axes[0], 'Time', 'Re $t$', 'Im $t$')
    for j in range(s.dim):
        n = name(j, s.dim)
        style(axes[j + 1], 'Solution', f'Re {n}', f'Im {n}')
    for ax in axes:
        ax.set_aspect('equal', adjustable='datalim')
    legend(axes[-1])
    steps = max(len(p[0]) for p in s.paths) - 1
    fig.suptitle(f'{steps} steps,  precision {s.prec} bits,  largest radius {s.rad:.1e}',
                 fontsize=10, color=MUTED, x=0.01, ha='left')
    return fig


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('file')
    ap.add_argument('-o')
    ap.add_argument('--phase', action='store_true')
    ap.add_argument('--steps', action='store_true')
    ap.add_argument('--ymax', type=float)
    ap.add_argument('--shift', type=lambda x: [float(v) for v in x.split(',')])
    ap.add_argument('--window', action='store_true', help=argparse.SUPPRESS)
    a = ap.parse_args()
    with open(a.file) as f:
        complex_time = f.readline().split()[1] == '0'
    s = Paths(a.file) if complex_time else Solution(a.file, a.shift)
    draw = paths_picture if complex_time else phase_picture if a.phase else (lambda s: steps_picture(s, a.ymax)) if a.steps else picture
    if a.o:
        matplotlib.use('Agg')
        set_style()
        draw(s).savefig(a.o, dpi=150)
        print(f'wrote {os.path.abspath(a.o)}', file=sys.stderr)
    elif a.window:
        os.remove(a.file)
        set_style()
        draw(s)
        import matplotlib.pyplot as plt
        plt.show()
    else:
        subprocess.Popen([sys.executable, os.path.abspath(__file__), a.file, '--window'] +
                         sys.argv[2:], start_new_session=True,
                         stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    if not a.window and len(s.t) < 2:
        print('no step was possible; more steps or a higher precision may help', file=sys.stderr)


if __name__ == '__main__':
    main()
