"""Exact rational members and path witnesses for the exterior-change theorem."""

from itertools import combinations
from pathlib import Path
import argparse
import json


def determinant(rows):
    (a, b, c, d), (e, f, g, h), (i, j, k, l), (s, t, u, v) = rows
    return ((a*f-b*e)*(k*v-l*u) - (a*g-c*e)*(j*v-l*t)
            + (a*h-d*e)*(j*u-k*t) + (b*g-c*f)*(i*v-l*s)
            - (b*h-d*f)*(i*u-k*s) + (c*h-d*g)*(i*t-j*s))


def chart(q):
    a, c, h, t = q
    return a + c + h - t


def outside(points, labels):
    """Choose a concrete power of two dominating all remaining terms.

    The same comparison covers the chart and every old three-point plane.
    No perturbation or infinitesimal coordinates are needed for replay.
    """
    axis = [points[v] for v in labels]
    comparisons = [[chart(v) for v in axis]]
    for tri in combinations(points.values(), 3):
        comparisons.append([determinant((*tri, v)) for v in axis])
    power = 1
    for row in comparisons:
        i = next(i for i, x in enumerate(row) if x)
        for j in range(i+1, 4):
            if row[j]:
                # Each trailing term has absolute size < 1/4 the leading one.
                gap = abs(row[j]).bit_length() - abs(row[i]).bit_length() + 3
                power = max(power, (gap+j-i-1)//(j-i))
    M = 2**power
    weights = (M**3, M**2, -M, -1)
    for row in comparisons:
        leading = next(x*y for x, y in zip(row, weights) if x)
        assert leading * sum(x*y for x, y in zip(row, weights)) > 0
    q = [sum(x*y for x, y in zip(column, weights)) for column in zip(*axis)]
    assert chart(q) > 0
    return q, power


def make(m):
    if m < 6 or m % 2:
        raise ValueError("m must be even and at least 6")
    a, c, p = 'a', 'c', 'p'
    r = [f'r{i}' for i in range(m+1)]
    u, v, d = r[0], r[1], r[-1]
    points = {a: [1, 0, 0, 0], c: [0, 1, 0, 0], p: [0, 0, -2, 1-2*m]}
    for i, vertex in enumerate(r):
        points[vertex] = [i*(3*m-i), i*i*(6*m-i), 1, i]
    assert all(chart(q) > 0 for q in points.values())
    cells = {f'T{i}': [a, c, r[i], r[i+1]] for i in range(m)}
    cells.update({f'W{i}': [c, r[i], r[i+1], d] for i in range(m-1)})
    powers = {}

    def attach(name, i, j, l, k):
        points[name], powers[name] = outside(points, (i, j, l, k))
        cells[name+'L'] = [name, i, j, l]
        cells[name+'R'] = [name, i, j, k]

    attach('y', u, d, v, c)
    attach('t', 'y', u, v, c)
    attach('z', v, d, 'y', r[2])
    attach('s', 'y', d, c, 'z')
    attach('b', 's', 'z', 'y', d)
    for i in range(2, m-1):
        attach(f'n{i}', d if i % 2 else a, r[i], r[i-1], r[i+1])
    attach('g', r[-2], d, a, r[-3])
    attach('h', 'g', r[-3], r[-2], d)

    start = 'bL bR sR sL yR tR tL yL zL zR'.split()
    end = [f'T{m-1}', 'gL', 'gR', 'hR', 'hL']
    old = start + 'W1 W0 T0 T1'.split()
    for i in range(2, m-1):
        old += [f'n{i}L', f'n{i}R']
        old += [f'W{i}', f'T{i}'] if i % 2 else [f'T{i}', f'W{i}']
    old += end

    # Only W0,W1 disappear. In particular every old fan cell survives.
    new = {k: t for k, t in cells.items() if k not in ('W0', 'W1')}
    new.update(S=[u, v, r[2], d], R=[c, u, v, r[2]], J=[c, u, r[2], d],
               X0=[p, a, c, u], Xm=[p, a, c, d])
    across, back = [], []
    for i in range(2, m-1):
        if i % 2:
            across += [f'n{i}L', f'n{i}R']
        across.append(f'W{i}')
    for i in range(m-2, 0, -1):
        back.append(f'T{i}')
        if i % 2 == 0:
            back += [f'n{i}R', f'n{i}L']
    path = start + ['S', 'J'] + across + back + ['R', 'T0', 'X0', 'Xm'] + end

    # Restricted alternative. Replace a full visibility ideal by p-cones.
    ideal = ['T0', 'T1', 'T2', 'n2R', 'n2L']
    coned = {k: t for k, t in cells.items() if k not in ideal}
    coned.update(D0=[p, c, u, v], U0=[p, a, u, v],
                 L1=[p, a, 'n2', v], L3=[p, a, 'n2', r[3]],
                 H3=[p, 'n2', r[2], r[3]], H1=[p, 'n2', v, r[2]],
                 D1=[p, c, v, r[2]], D2=[p, c, r[2], r[3]],
                 X3=[p, a, c, r[3]], Xm=[p, a, c, d])
    change = 'W1 W0 D0 U0 L1 L3 H3 H1 D1 D2'.split()
    conepath = start + change + across + back[:back.index('T3')+1] + ['X3', 'Xm'] + end

    for mesh, walk in [(cells, old), (new, path), (coned, conepath)]:
        assert len(walk) == len(mesh) and set(walk) == set(mesh)
        assert all(len(set(mesh[x]) & set(mesh[y])) == 3 for x, y in zip(walk, walk[1:]))
    return dict(m=m, chart="A+C+h-t", points=points, powers=powers, old=cells, order=old,
                repair=new, path=path, ideal=ideal, coned=coned, conepath=conepath)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sizes', nargs='*', type=int, default=[6, 8])
    parser.add_argument('--output', type=Path, help='write a JSON certificate per size here')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for n in args.sizes:
        data = make(n)
        name = f'fan{n}.json'
        # Hex keeps very large homogeneous coordinates exact even past
        # Python's decimal conversion limit for the longer examples.
        if max(data['powers'].values()) > 4000:
            data['points'] = {k: list(map(hex, v)) for k, v in data['points'].items()}
        raw = json.dumps(data, indent=2) + '\n'
        if args.output:
            (args.output / name).write_text(raw)
        else:
            assert Path(__file__).with_name(name).read_text() == raw, name
        print(name, len(data['points']), 'vertices, path lengths',
              [len(data[k]) for k in ('order', 'path', 'conepath')],
              'max power', max(data['powers'].values()))
