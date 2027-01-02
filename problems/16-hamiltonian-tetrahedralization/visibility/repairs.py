"""Certificates for the polytope Y with axial sites at distance three.

No arguments are needed for the small checks. With log files from the
two C++ programs, compare their equality orders with the supplied table.
"""

from collections import Counter
from functools import cache
from itertools import combinations, pairwise, product
from math import gcd
from pathlib import Path
import sys


if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

X = tuple(tuple(a if i == j else 0 for j in range(3))
          for i in range(3) for a in (-3, 3)) + tuple(product((-2, 2), repeat=3))
N = len(X)
V = tuple((*x, 1) for x in X)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def opposite(row):
    return tuple(-x for x in row)


def perpendicular(a, b, c):
    """Alternating list of the four maximal minors."""
    out = []
    for i in range(4):
        j, k, l = ((i+t) % 4 for t in (1, 2, 3))
        z = (a[j]*(b[k]*c[l]-b[l]*c[k]) +
             a[k]*(b[l]*c[j]-b[j]*c[l]) +
             a[l]*(b[j]*c[k]-b[k]*c[j]))
        out.append(z if i % 2 == 0 else -z)
    return tuple(out)


def masks(k):
    return (sum(1 << i for i in s) for s in combinations(range(N), k))


def labels(m):
    return tuple(i for i in range(N) if (m >> i) & 1)


def parse(s):
    sites = tuple(int(j, 16) for j in s)
    u = sum(1 << i for i in sites)
    assert len(s) == 4 and labels(u) == sites
    return u


def faces(t):
    return tuple(t ^ (1 << i) for i in labels(t))


def row(f):
    return perpendicular(*(V[i] for i in labels(f)))


def det(t):
    a, b, c, d = labels(t)
    return dot(perpendicular(V[a], V[b], V[c]), V[d])


planes = {f: row(f) for f in masks(3)}
weights = {t: abs(det(t)) for t in masks(4)}
positive = {t for t, w in weights.items() if w}
hull, tests = set(), []
for f, h in planes.items():
    high = sum(1 << i for i, x in enumerate(V) if dot(h, x) > 0)
    low = sum(1 << i for i, x in enumerate(V) if dot(h, x) < 0)
    if not high or not low:
        assert high | low | f == (1 << N) - 1
        hull.add(f)
    tests.append((high, low))
volume = sum(abs(planes[f][-1]) for f in hull)
assert len(planes) == 364 and len(positive) == 878
assert len(hull) == 24 and volume == 576
assert set().union(*(set(labels(f)) for f in hull)) == set(range(N))


@cache
def compatible(s, t):
    """Apply the weak-separator criterion to a pair of distinct cells."""
    need = s ^ t
    assert need
    for a, b in tests:
        if (not (s & a or t & b)) or (not (s & b or t & a)):
            need &= ~(a | b)
            if not need:
                return True
    return False


def strict_pairs():
    """Radon partition of each full-support five-site circuit."""
    count = 0
    sides = set()
    for u in masks(5):
        co = [(-1)**i * det(t) for i, t in enumerate(faces(u))]
        assert all(sum(v*V[j][k] for v, j in zip(co, labels(u))) == 0 for k in range(4))
        if 0 in co:
            continue
        lo = [j for j, v in zip(labels(u), co) if v < 0]
        hi = [j for j, v in zip(labels(u), co) if v > 0]
        tips, base = sorted((lo, hi), key=len)
        assert (len(tips), len(base)) == (2, 3)
        sides.update(u ^ (1 << j) for j in tips)
        count += 1
    assert (count, len(sides), min(weights[t] for t in sides)) == (916, 506, 16)
    return sides


def check_weights():
    classes = Counter(weights.values())
    assert [classes[k] for k in (9, 12, 16)] == [24, 60, 48]
    for t in positive:
        w = weights[t]
        axes = [i for i in labels(t) if i < 6]
        if len(axes) < 2:
            assert w >= 16
        elif len(axes) == 2:
            assert w == 12 or w >= 24
        elif w == 9:
            assert len(axes) == 3 and len({i//2 for i in axes}) == 3
            tip = X[max(labels(t))]
            assert sum(dot(X[i], tip) < 0 for i in axes) == 1
        else:
            assert w >= 27
    # The highest factors within each of the two groups in the sorted chart.
    assert weights[parse('13CD')] == 12 and weights[parse('1BCD')] == 16
    print("Weights 9, 12, 16 have multiplicities 24, 60, 48.")


def check_mesh(mesh):
    assert len(mesh) == len(set(mesh)) and set(mesh) <= positive
    assert sum(weights[t] for t in mesh) == volume
    assert all(compatible(u, v) for u, v in combinations(mesh, 2))
    incidence = Counter(f for t in mesh for f in faces(t))
    assert set(incidence.values()) == {1, 2}
    assert {f for f, k in incidence.items() if k == 1} == hull


def complete(path, gap):
    assert min(weights[t] for t in positive)*2 > gap
    assert sum(weights[t] for t in path) == volume-gap
    # The sole possible missing cell must have exactly these four faces.
    exposed = Counter(f for t in path for f in faces(t))
    left = {f for f, k in exposed.items() if k == 1} ^ hull
    missing, = (t for t in positive if set(faces(t)) == left)
    assert weights[missing] == gap
    check_mesh(path + (missing,))
    neighbors = tuple(i for i, t in enumerate(path, 1) if (t & missing) in planes)
    return missing, neighbors


def directed_face(u, v):
    f = u & v
    h = planes[f]
    i = (u ^ f).bit_length() - 1
    j = (v ^ f).bit_length() - 1
    assert dot(h, V[i])*dot(h, V[j]) < 0
    return h if dot(h, V[i]) > 0 else opposite(h)


def backward(path, q):
    steps = [dot(directed_face(u, v), q) for u, v in pairwise(path)]
    assert all(steps)
    return [i for i, v in enumerate(steps, 1) if v < 0]


def equality_table():
    paths = []
    types = Counter()
    flippable = strict_pairs()
    for line in Path(__file__).with_name("maxima.txt").read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        q = tuple(map(int, parts[:4]))
        assert q[0] > q[1] > q[2] > 0 and q[3] > 0
        path = tuple(map(parse, parts[5:]))
        assert not backward(path, q)
        t, contacts = complete(path, 12)
        assert t == parse(parts[4]) and t not in flippable
        types[len(path), contacts] += 1
        if len(path) == 24:
            j, k = contacts
            assert k == j+1
            full = path[:j] + (t,) + path[j:]
            assert len(backward(full, q)) == 1
        paths.append(path)
    assert len(paths) == len(set(paths)) == 16
    assert types == {(23, (5, 19)): 4, (24, (3, 4)): 3, (24, (21, 22)): 9}
    print("The sixteen equality rows and their unique completions agree.")
    return paths


def repair(paths):
    # Undo the three-cell visit of row 6 and change the omitted neighbor.
    u = (90, 49, 41, 17)
    p = paths[5]
    assert not backward(p, u)
    short = p[:20] + (parse('079B'),) + p[22:]
    assert not backward(short, u)
    assert complete(short, 16) == (parse('579B'), (5, 21))
    assert short[20] == parse('079B')
    replacement = tuple(map(parse, ['059B', '0579', '057B']))
    long = short[:20] + replacement + short[21:]
    assert long == p[:21] + (parse('0579'),) + p[21:]
    assert (short[19] & short[20]) == (long[19] & long[20])
    assert (short[20] & short[21]) == (long[22] & long[23])
    check_mesh(long)
    assert backward(long, u) == [22] and labels(long[21] & long[22]) == (0, 5, 7)
    print("The weight-560 path admits one flip. Backward step 22 crosses face 057.")


def orders(mesh):
    """Enumerate directed Hamiltonian paths using whole triangular faces."""
    graph = {t: [u for u in mesh if (u & t) in planes] for t in mesh}

    def visit(path, left):
        if not left:
            yield path
        else:
            for u in graph[path[-1]]:
                if u in left:
                    yield from visit(path + (u,), left - {u})

    for t in mesh:
        yield from visit((t,), set(mesh) - {t})


def chambers(normals):
    """All open side patterns. The four coordinate planes ensure pointed cones."""
    all_rows = normals + [tuple(int(i == j) for j in range(4)) for i in range(4)]
    rays = set()
    for triple in combinations(all_rows, 3):
        v = perpendicular(*triple)
        d = gcd(*v)
        if not d:
            continue
        p = tuple(x//d for x in v)
        if p[3] >= 0:
            rays.add(p)
        if p[3] <= 0:
            rays.add(opposite(p))

    def divide(candidates, start):
        for k in range(start, len(all_rows)-1):
            h = all_rows[k]
            up = [r for r in candidates if dot(h, r) >= 0]
            if len(up) == len(candidates):
                continue
            low = [r for r in candidates if dot(h, r) <= 0]
            if len(low) == len(candidates):
                continue
            yield from divide(up, k+1)
            yield from divide(low, k+1)
            return
        q = tuple(map(sum, zip(*candidates)))
        assert q[3] > 0 and all(dot(h, q) for h in all_rows)
        yield sum(1 << j for j, h in enumerate(normals) if dot(h, q) > 0)

    return set(divide(list(rays), 0))


def best_by_order(mesh, paths):
    """An order uses only some of the internal faces. Count wrong signs there."""
    internal = [t & u for t, u in combinations(mesh, 2) if (t & u) in planes]
    location = {f: i for i, f in enumerate(internal)}
    assert len(location) == len(internal) == 36
    signs = chambers([planes[f] for f in internal])
    costs = Counter()
    for path in paths:
        used, positive_steps = 0, 0
        for t, u in pairwise(path):
            f = t & u
            bit = 1 << location[f]
            assert not used & bit
            used |= bit
            if directed_face(t, u) == planes[f]:
                positive_steps |= bit
        costs[min(((s ^ positive_steps) & used).bit_count() for s in signs)] += 1
    return len(signs), costs


def reflect(mesh, signs):
    permutation = [X.index(tuple(v*s for v, s in zip(p, signs))) for p in X]
    return {sum(1 << permutation[i] for i in labels(t)) for t in mesh}


def nonconsecutive(paths):
    a = (11, 3, 1, 1)
    assert all(dot(h, a) for h in planes.values())
    assert [p for p in paths if not backward(p, a)] == [paths[1]]
    meshes = [p + (complete(p, 12)[0],) for p in paths[:4]]
    assert reflect(meshes[1], (1, 1, -1)) == set(meshes[2])
    assert reflect(meshes[1], (-1, -1, 1)) == set(meshes[3])
    for i, mesh in enumerate(meshes[:2]):
        routes = list(orders(mesh))
        count, costs = best_by_order(mesh, routes)
        print("Row", i+1, "orders", len(routes), "side patterns", count,
              "minima", sorted(costs.items()))
        frequencies = [costs[j] for j in range(2, 10)]
        assert sum(frequencies) == len(routes)
        if i == 0:
            assert frequencies == [1, 5, 17, 44, 55, 57, 33, 0]
            assert (len(routes), count, min(costs)) == (212, 2192, 2)
            indices = list(range(23, 5, -1)) + [3, 2, 1, 4, 5, 24]
            q, wrong = (-11, 1, 3, 1), [21, 22]
        else:
            assert frequencies == [0, 0, 4, 26, 76, 60, 30, 8]
            assert (len(routes), count, min(costs)) == (204, 1748, 4)
            data = Counter(len(backward(path, a)) for path in routes)
            assert sorted(data) == list(range(6, 18))
            assert [data[j] for j in sorted(data)] == [14, 26, 8, 6, 19, 29, 29, 19, 6, 8, 26, 14]
            indices = [6, 12, 18, 17, 16, 15, 14, 13, 3, 2, 1, 4, 5,
                       24, 19, 20, 23, 22, 21, 11, 10, 9, 7, 8]
            q, wrong = (3, -8, 5, 1), [3, 4, 9, 18]
        witness = tuple(mesh[j-1] for j in indices)
        assert witness in routes and backward(witness, q) == wrong
        assert all(dot(h, q) for h in planes.values())


def compare(log, paths):
    lines = Path(log).read_text().splitlines()
    winners = [tuple(map(int, s.split()[1:])) for s in lines if s.startswith("Order ")]
    assert sorted(winners) == sorted(paths)
    rows = [list(map(int, s.split())) for s in lines if s and s[0].isdigit()]
    assert [k for k, n, w in rows] == list(range(1, 26))
    assert sum(n for k, n, w in rows) == 265575242 and max(w for k, n, w in rows) == 564
    print("Confirmed all orders and the aggregate counts in", log)
    return rows


def main():
    check_weights()
    paths = equality_table()
    repair(paths)
    nonconsecutive(paths)
    summaries = [compare(log, paths) for log in sys.argv[1:]]
    assert all(data == summaries[0] for data in summaries)


if __name__ == "__main__":
    main()
