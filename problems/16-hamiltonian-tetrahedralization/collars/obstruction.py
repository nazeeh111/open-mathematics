"""A Hamiltonian cycle on a type obstructing all retained inner cones.

Read the old 84-point realization and the old 157-cell cycle. Replace
each of its 164 facets by the same seven-site cap. All geometry of both
cycles is independently checked in audit.py.
"""
import argparse
from itertools import combinations
import json
from pathlib import Path

from audit import verify
from lift import source, plane, det

if not __debug__:
    raise RuntimeError("assertions required")

HERE = Path(__file__).resolve().parent
POINTS = [[0, 0, 0], [30, 0, 0], [0, 30, 0], [6, 4, 8],
          [20, 6, 8], [4, 20, 8], [10, 10, 12]]
DISK = [[6, 3, 4], [3, 0, 1], [3, 1, 4],
        [6, 4, 5], [4, 1, 2], [4, 2, 5],
        [6, 5, 3], [5, 2, 0], [5, 0, 3]]
PATH = [1, 2, 0, 3, 6, 8, 7, 5, 4]


def cap_check():
    assert not set.intersection(*map(set, DISK))
    assert min(-det(POINTS, f+[q]) for f in DISK for q in range(7) if q not in f) == 192
    for a in range(3):
        b = (a+1) % 3
        for x in a+3, b+3:
            assert det(POINTS, [6, a, b, x]) > 0
    assert sorted(PATH) == list(range(9))
    assert {0, 1}.issubset(DISK[PATH[0]]) and {1, 2}.issubset(DISK[PATH[-1]])
    assert all(len(set(DISK[i]) & set(DISK[j])) == 2 for i, j in zip(PATH, PATH[1:]))


def insert(cycle, f, new, path=PATH, per=3):
    i, = [j for j, t in enumerate(cycle) if set(f).issubset(t)]
    p, = set(cycle[i])-set(f)
    # Consecutive steps identify the two old edges in the oriented rim.
    def mark(t):
        return next(j for j in range(3) if f[j] in t and f[(j+1) % 3] in t)
    a, b = mark(cycle[i-1]), mark(cycle[(i+1) % len(cycle)])
    assert a != b
    if (a+1) % 3 == b:
        row = [(u+per*a) % len(path) for u in path]
    else:
        row = [(u+per*b) % len(path) for u in reversed(path)]
    patch = [sorted([p, *new[u]]) for u in row]
    assert len(set(cycle[i-1]) & set(patch[0])) == 3
    assert len(set(cycle[(i+1) % len(cycle)]) & set(patch[-1])) == 3
    cycle[i:i+1] = patch


def example(fac):
    cap_check()
    P, F, _ = source('hard')
    walk = json.loads((HERE.parent/'gluing'/'cycle.json').read_text())
    print('original', verify(dict(points=P, cycle=walk, boundary=F))[:-1], flush=True)
    scale = 30*10**fac
    X = [[v*scale for v in t] for t in P]
    T, K, stacks = [], [], list(range(len(P)))
    for f in F:
        a, b, c = f
        w, _ = plane(P, f)
        j = max(range(3), key=lambda i: abs(w[i]))
        v = list(f)
        for x, y, h in POINTS[3:]:
            q = [(scale//30)*((30-x-y)*r+x*s+y*t) for r, s, t in zip(P[a], P[b], P[c])]
            q[j] += h*(1 if w[j] > 0 else -1)
            v.append(len(X))
            X.append(q)
        stacks.append(v[6])
        for i in range(3):
            tri = [v[6], v[i], v[(i+1) % 3]]
            K.append(tri)
            assert all(det(X, tri+[v[k+3]]) > 0 for k in (i, (i+1) % 3))
        patch = [[v[i] for i in t] for t in DISK]
        T.extend(patch)
        insert(walk, f, patch)
    # Check the intermediate core on the old points and the cap peaks.
    assert len(K) == 2*len(stacks)-4 == 492
    assert all(det(X, t+[i]) < 0 for t in K for i in stacks if i not in t)
    assert len(X) == 740 and len(T) == 1476 and len(walk) == 1469
    obj = dict(points=X, boundary=T, cycle=walk, scale=fac)
    stats = verify(obj)
    print('expanded', stats[:-1], flush=True)
    assert not stats[3]
    # Count absent triangles over old edges, omitting edges through the apex.
    old = {tuple(sorted(e)) for f in F for e in combinations(f, 2)}
    assert len(old) == 246
    faces = set(f for t in walk for f in combinations(t, 3))
    defects = [sum(tuple(sorted([i,a,b])) not in faces for a,b in old if i not in (a,b))
               for i in range(len(X))]
    assert min(defects) >= 4  # A cycle has no endpoint slots.
    print('defects over all 740 apices', min(defects), max(defects),
          'attaining minimum', defects.count(min(defects)))
    return obj


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--out')
    parser.add_argument('--fac', type=int, default=35)
    options = parser.parse_args()
    result = example(options.fac)
    if options.out:
        Path(options.out).write_text(json.dumps(result, separators=(',', ':'))+'\n')
