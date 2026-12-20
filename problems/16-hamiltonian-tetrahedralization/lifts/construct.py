"""Produce the narrow triangular disks and an exact 818-vertex cycle.

Run with Python 3.10 or later, with assertions enabled. The arithmetic
of the displayed example is over Z and Q. For the independent tests of
the written inequalities run audit.py as well.
"""
import argparse
from fractions import Fraction as F
from math import gcd, lcm
from pathlib import Path
from runpy import run_path
import json

if not __debug__:
    raise RuntimeError('Checks require Python assertions enabled')

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
CAP = run_path(str(BASE / 'simple/owner-panels.py'))['template']
LIB = run_path(str(BASE / 'factors/terminal-cycle.py'))
J, L = 6, 7
POLES = [(0, 0, 6), (0, 0, -6)]
RIM = [(6, 0, 0), (3, 5, 0), (-3, 5, 0), (-6, 0, 0), (-3, -5, 0), (3, -5, 0)]
ROUTES = {
    7: [0,1,4,9,14,17,18,15,19,23,27,26,22,25,30,29,34,37,35,31,32,36,33,28,24,21,20,16,12,13,8,3,7,2],
    11: [0,1,4,9,14,17,21,24,28,33,27,26,32,36,37,34,29,30,35,31,25,22,18,15,11,10,5,6,2,7,12,13,8,3],
}


def scaled(points):
    scale = lcm(*(F(x).denominator for p in points for x in p))
    result = [tuple(int(x*scale) for x in p) for p in points]
    g = gcd(*(x for p in result for x in p))
    return [tuple(x//g for x in p) for p in result]


def recipe():
    """Local chart over DEF. The extra triangles on the left miss the cut."""
    points, faces = CAP()
    assert faces[0] == (0, 1, 2)
    u = [(F(0), F(0), F(0)), (F(1), F(0), F(0)), (F(0), F(1), F(0))]
    link = [0] + list(range(L+1, 2, -1)) + [2]
    steps = []
    for j in range(L-1, 0, -1):
        t = F(j, L)
        assert len(u) == link[j]
        steps.append(((0, 1, link[j+1]), link[j]))
        u.append((t*(1-t)/32, t, t*(1-t)*(1+t/2)))
    disks = []
    for a, b in zip(link, link[1:]):
        rim = [a, 1, b]
        xyz = [u[i] for i in rim]
        ids = rim + list(range(len(u), len(u) + 18))
        for x, y, z in points[3:]:
            w = [(1-x-y)*r + x*s + y*t for r, s, t in zip(*xyz)]
            w[2] += z/2**32
            u.append(tuple(w))
        disks.append(ids)
    chart = [(x+y/16, y, z) for x, y, z in u]
    assert len({x for x, y, z in chart}) == len(chart)
    assert all(F(1, 16) < x < 1 for x, y, z in chart[2+L:])
    return chart, steps, disks, points, faces


def lift(i, chart):
    a, b, c = POLES[0], RIM[i], RIM[(i+1) % J]
    beta = F(103+3*i, 360)
    gamma = F(137-2*i, 360)
    center = [(1-beta-gamma)*r + beta*s + gamma*t for r,s,t in zip(a,b,c)]
    direction = [(s-x)+F(73+4*i,90)*(t-x) for x,s,t in zip(center,b,c)]
    side = [t-x for t,x in zip(c,center)]
    d = center[:]
    d[2] += F(1, 64)
    for x, y, z in chart:
        w = [u + x*v/2**32 + y*t/2**124 for u,v,t in zip(d,direction,side)]
        w[2] += z/2**260
        yield tuple(w)


def construct():
    chart, steps, disks, patch, faces = recipe()
    points = POLES + RIM
    rim = [(2+i, 2+(i+1) % J) for i in range(J)]
    shell = {frozenset((s, a, b)) for s in [0, 1] for a,b in rim}
    loop = [frozenset((0, 1, a, b)) for a,b in rim]
    panels = []

    def stack(f, tip):
        f = frozenset(f)
        LIB['stack'](loop, f, tip)
        shell.remove(f)
        shell.update(f-{i} | {tip} for i in f)

    for i, (a,b) in enumerate(rim):
        off = len(points)
        points.extend(lift(i, chart))
        stack((0,a,b), off)
        stack((a,b,off), off+1)
        stack((b,off,off+1), off+2)
        for f, tip in steps:
            stack((off+v for v in f), off+tip)
        panels.append([])
        for local in disks:
            ids = [off+j for j in local]
            panels[-1].append(ids)
            apply = [frozenset(ids[j] for j in tri) for tri in faces]
            choices = {p: [apply[k] | {ids[p]} for k in walk]
                       for p, walk in ROUTES.items()}
            loop = LIB['attach'](loop, apply[0], choices)
            shell.remove(apply[0])
            shell.update(apply[1:])
    LIB['check'](loop, shell)
    assert len(points) == J*(19*L+3)+2
    return dict(points=scaled(points), chart=scaled(chart), disks=panels,
                facets=sorted(map(sorted, shell)), cycle=list(map(sorted, loop)),
                patch=dict(points=scaled(patch), faces=faces, routes=ROUTES))


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--emit', action='store_true', help='write the checked combinatorial construction')
    args = arg.parse_args()
    data = construct()
    raw = json.dumps(data, separators=(',', ':')) + '\n'
    path = HERE / 'narrow.json'
    if args.emit:
        path.write_text(raw)
    assert path.read_text() == raw
    print(len(data['points']), 'vertices,', len(data['facets']), 'triangles,',
          len(data['cycle']), 'cells,', len(raw), 'bytes')


if __name__ == '__main__':
    main()
