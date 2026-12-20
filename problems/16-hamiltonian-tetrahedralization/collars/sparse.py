"""Realize the smaller family using one new site per selected edge.

Only the selected edges are subdivided, with no private interior sites.
The complete integer realization and cycle are audited by audit.py.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations
import argparse
import json
from pathlib import Path

from graph import from_facets, edge
from lift import plane, shared, source, det
from tree import compact
from audit import verify

if not __debug__:
    raise RuntimeError("assertions required")


def realize(P, F, route, support, z, fac):
    n = len(F)
    scale = 30*10**fac
    height = 10000
    X = [[i*scale for i in x] for x in P]
    on = defaultdict(set)
    idx = {}
    for i, j in sorted(support):
        key = tuple(sorted(set(F[i]) & set(F[j])))
        a, b = key
        on[i].add(key)
        on[j].add(key)
        idx[key] = len(X)
        X.append([(t+u)*(scale//2) for t, u in zip(P[a], P[b])])
    demand = defaultdict(list)
    local = {}
    for i, sides in on.items():
        f = F[i]
        p = min(set.intersection(*(set(e) for e in sides)))
        a = f.index(p)
        p, x, y = f[a:]+f[:a]
        w, _ = plane(P, f)
        mult = height*max(map(abs, w))
        for v, h in [(x, 5), (y, 4)]:
            if edge(p, v) in sides:
                demand[edge(p, v)].append((w, mult*h))
        local[i] = (p, x, y)
    for k, i in idx.items():
        X[i] = [a+b for a, b in zip(X[i], shared(demand[k]))]
    boundary = []
    lumps = {}
    for i, f in enumerate(F):
        if not on[i]:
            boundary.append(f)
            continue
        p, x, y = local[i]
        ids = [p, x, y]+[idx[e] for e in sorted(on[i])]
        # Compute the upper faces of the tetrahedron or bipyramid. Ignore
        # the core face and the contacts across split sides.
        contacts = {tuple(sorted([p, q, idx[edge(p, q)]])) for q in [x, y]
                    if edge(p, q) in on[i]}
        surface = []
        for t in combinations(sorted(ids), 3):
            if t in contacts or t == tuple(sorted(f)):
                continue
            d = [det(X, t+(v,)) for v in ids if v not in t]
            if max(d) < 0 or min(d) > 0:
                surface.append(t if max(d) < 0 else t[::-1])
        assert len(surface) == 1+len(on[i])
        boundary.extend(surface)
        lumps[i] = [[p, *t] for t in surface if p not in t]
        assert len(lumps[i]) == len(on[i])
    cells = []
    for j, v in enumerate(route):
        if v >= n:
            cells.append(sorted([z, *F[v-n]]))
            continue
        a = route[j-1]
        row = lumps[v]
        if len(row) == 2:
            q = tuple(sorted(set(F[v]) & set(F[a])))
            if idx[q] not in row[0] or not set(q).issubset(row[0]):
                row = row[::-1]
        cells.extend(sorted(t) for t in row)
    assert len(cells) == len(F)-sum(z in t for t in F)+2*len(support)
    ans = dict(points=X, cycle=cells, boundary=boundary)
    stats = verify(ans)
    assert stats[3] == 0
    return ans, stats


def main(which, z, fac, out):
    P, F, col = source(which)
    G = from_facets(F, col)
    n = len(G)
    options = []
    for v in ([z] if z is not None else range(len(P))):
        S = {i for i, f in enumerate(F) if v in f}
        for perm in permutations(range(3)):
            H = [tuple(row[j] for j in perm) for row in G]
            cost, tree, support, keep, path = compact(H, S)
            options.append((len(keep), len(support), cost, v, perm, keep, path))
    m, e, r, v, perm, keep, path = min(options)
    print(which, 'trials', len(options), 'apex', v, 'colors', perm, 'horizontal', r,
          'split edges before and after shortening', e, m)
    print('shortened histogram', sorted(Counter(t[0] for t in options).items()))
    obj, result = realize(P, F, path, keep, v, fac)
    print('vertices, cells, boundary triangles, quadrilaterals, degree counts', result[:-1])
    if out:
        obj.update(core=which, apex=v, scale=fac, colors=perm, split=sorted(keep))
        Path(out).write_text(json.dumps(obj, separators=(',', ':'))+'\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('name', choices=['tetra', 'ico', 'poles', 'hard'])
    parser.add_argument('--apex', type=int)
    parser.add_argument('--fac', type=int, default=25)
    parser.add_argument('--out')
    args = parser.parse_args()
    main(args.name, args.apex, args.fac, args.out)
