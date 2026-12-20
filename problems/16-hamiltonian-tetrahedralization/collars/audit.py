"""Check an integer Hamiltonian mesh directly, without any construction code.

The trusted input is a list of points. The verifier derives the boundary from
the ordered tetrahedra and proves that its triangles tile exposed faces of the
convex hull. It also checks a supplied oriented boundary if one is present.
Facets in these certificates are triangles or quadrilaterals.
"""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
import json
from pathlib import Path


def check(test, why):
    if not test:
        raise ValueError(why)


def sign(t):
    return (-1)**sum(a > b for a, b in combinations(t, 2))


def det(a, b, c):
    return (a[0]*(b[1]*c[2]-c[1]*b[2]) +
            a[1]*(b[2]*c[0]-c[2]*b[0]) +
            a[2]*(b[0]*c[1]-c[0]*b[1]))


def verify(obj):
    P = obj['points']
    n = len(P)
    check(all(len(x) == 3 and all(type(t) is int for t in x) for x in P), 'point')
    check(n == len(set(map(tuple, P))), 'coincident points')

    def label(t, size):
        check(len(t) == len(set(t)) == size and
              all(type(a) is int and 0 <= a < n for a in t), 'label')
        return tuple(sorted(t))

    def minor(t):
        return det(*(P[i] for i in t))

    tiles = [label(t, 4) for t in obj['cycle']]
    check(3 <= len(tiles) == len(set(tiles)), 'cycle length or repeated cell')
    walls = defaultdict(list)
    volume = 0
    for i, t in enumerate(tiles):
        check(len(set(t).intersection(tiles[i-1])) == 3, 'missing dual step')
        bd = [(t[:j]+t[j+1:], (-1)**j) for j in range(4)]
        d = sum(m*minor(f) for f, m in bd)
        check(d != 0, 'flat cell')
        volume += abs(d)
        for f, m in bd:
            walls[f].append((i, m if d > 0 else -m))
    triangles = {}
    degree = [4]*len(tiles)
    for f, owners in walls.items():
        if len(owners) == 1:
            i, s = owners[0]
            triangles[f] = s
            degree[i] -= 1
        else:
            check(len(owners) == 2 and owners[0][1]+owners[1][1] == 0,
                  'uncancelled interior triangle')
    check(all(x >= 2 for x in degree), 'dual degree')
    check(len(triangles) == 2*n-4, 'boundary size')
    if 'boundary' in obj:
        claimed = {label(f, 3): sign(f) for f in obj['boundary']}
        check(len(claimed) == len(obj['boundary']) and claimed == triangles,
              'claimed boundary')
    check(volume == sum(s*minor(f) for f, s in triangles.items()), 'signed volume')

    # Three projective cofactors and a constant define each outward plane.
    forms = defaultdict(list)
    arcs = Counter()
    contacts = [[] for _ in P]
    center = [sum(row) for row in zip(*P)]
    pyramid = 0
    for f, s in triangles.items():
        u, v, w = (P[i] for i in f)
        columns = list(zip(u, v, w))
        a, b, c = (s*det(columns[i], columns[(i+1) % 3], [1, 1, 1]) for i in (1, 2, 0))
        h = s*minor(f)
        on = []
        for q, (x, y, z) in enumerate(P):
            d = h-a*x-b*y-c*z
            check(d >= 0, 'nonexposed wall')
            if d == 0:
                on.append(q)
        check(len(on) in (3, 4) and set(f).issubset(on), 'facet')
        height = n*h-a*center[0]-b*center[1]-c*center[2]
        check(height > 0, 'interior barycenter')
        pyramid += height
        forms[tuple(on)].append(f)
        for q in on:
            contacts[q].append(set(on))
        trip = f if s > 0 else f[::-1]
        arcs.update(zip(trip, trip[1:]+trip[:1]))
    check(pyramid == n*volume, 'sum of volumes from barycenter')
    check(all(count == arcs[j, i] == 1 for (i, j), count in arcs.items()), 'boundary edge')
    for q, row in enumerate(contacts):
        check(row and set.intersection(*row) == {q}, 'point not exposed individually')
    # All points are now extreme. Each list is a polygon in convex position.
    # Opposite induced directions on the common edge place the two triangles
    # of a quadrilateral on opposite sides of its diagonal.
    for on, faces in forms.items():
        check(len(faces) == len(on)-2 and set().union(*map(set, faces)) == set(on),
              'incomplete exposed polygon')
    # Replacing each quadrilateral by the two triangles just counted gives
    # 2n-4 faces, hence leaves no other facet by Euler's formula.
    return (n, len(tiles), len(triangles), sum(len(f) == 4 for f in forms),
            tuple(degree.count(i) for i in (2, 3, 4)), volume)


def negative(obj):
    def fails(copy):
        try:
            verify(copy)
        except ValueError:
            return
        raise AssertionError('corruption accepted')

    T, P = obj['cycle'], obj['points']
    fails(dict(obj, cycle=T+[T[0]]))
    fails(dict(obj, cycle=T[1:]))
    fails(dict(obj, cycle=T[:1]+T[2:]+T[1:2]))
    fails(dict(obj, points=P+[P[0]]))
    fails(dict(obj, points=P+[[1, 1, 1]]))
    fails(dict(obj, boundary=[obj['boundary'][0][::-1]]+obj['boundary'][1:]))
    print('rejected six invalid variants')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('certificates', type=Path, nargs='*')
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    for path in args.certificates or [base/'tetra.json', base/'hard.json']:
        mesh = json.loads(path.read_text())
        print(path.name, verify(mesh), flush=True)
        if len(mesh['points']) == 48:
            negative(mesh)
