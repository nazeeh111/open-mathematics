"""A strictly lifted spanning polygon and a marked exchange on the 44-face map.

Run with python3 -B spanning.py, Python 3.10 or newer, with assertions enabled.
Brendan D. McKay, Plane graphs, nonham44m4.pc record 548 (one-based).
https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted by taking the plane dual and renumbering sites and faces from zero.
The coordinates and orders are new. No external data or packages are used.
"""

from collections import Counter
from functools import cache
from itertools import combinations
from math import lcm

if not __debug__:
    raise RuntimeError("Use Python without -O. The replay needs assertions.")


# Read in rows. Sites and all listed triangles use zero-based indices.
DATA = """
0 1 2   0 1 3   1 2 4   0 2 5
0 3 6   1 3 7   1 4 7   2 4 8
2 5 8   0 5 6   3 6 9   3 7 9
4 7 10   4 8 10   5 8 11   5 6 11
6 9 11   7 9 12   7 10 13   8 10 14
8 11 12   9 11 12   7 12 15   7 13 16
10 13 14   8 14 17   8 12 15   7 15 18
7 16 19   13 16 20   13 14 20   14 17 21
8 15 17   15 17 18   7 18 19   16 19 22
16 20 22   14 20 21   17 21 23   17 18 23
18 19 23   19 22 23   20 21 22   21 22 23
"""
labels = list(map(int, DATA.split()))
T = [frozenset(labels[i:i + 3]) for i in range(0, len(labels), 3)]
G = [[j for j, u in enumerate(T) if len(t & u) == 2] for t in T]


def area(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def orient(P, face, j):
    a, b, c = [P[i] for i in face]
    d = P[j]
    x, y, z = [(u[0] * d[3] - d[0] * u[3], u[1] * d[3] - d[1] * u[3],
                u[2] * d[3] - d[2] * u[3]) for u in (a, b, c)]
    return (x[0] * (y[1] * z[2] - y[2] * z[1])
            + x[1] * (y[2] * z[0] - y[0] * z[2])
            + x[2] * (y[0] * z[1] - y[1] * z[0]))


def edges(face):
    return {tuple(sorted(e)) for e in combinations(face, 2)}


def binary(x):
    while x:
        i = x & -x
        yield i.bit_length() - 1
        x ^= i


def census(G):
    # Enumerate all perfect matchings of the cubic graph.
    n = len(G)
    masks = [sum(1 << w for w in nb) for nb in G]
    mate = [-1] * n
    factors = Counter()

    def rec(todo):
        if not todo:
            left, components = set(range(n)), 0
            while left:
                components += 1
                a = next(iter(left))
                while a in left:
                    left.remove(a)
                    a = next((w for w in G[a] if w in left and w != mate[a]), -1)
            factors[components] += 1
            return
        i = min(binary(todo), key=lambda v: (todo & masks[v]).bit_count())
        for j in binary(masks[i] & todo):
            mate[i], mate[j] = j, i
            rec(todo ^ (1 << i) ^ (1 << j))

    rec((1 << n) - 1)
    return dict(sorted(factors.items()))


N = 24
V = set(range(N))
F = 7
A, B, C = (2, 4, 8)
order = [7, 2, 13, 8, 6, 19, 14, 3, 5, 24, 11, 30, 10, 17, 29, 22, 36, 27, 35, 33, 39, 38]
patch = set(order)
assert len(G) == len(T) == 44 and T[F] == {A, B, C}
E = set().union(*(edges(t) for t in T))
assert len(E) == 66
assert {frozenset(t) for t in combinations(V, 3) if edges(t) <= E} == set(T)
assert min(sum(i in e for e in E) for i in V) == 5
assert len(set(T)) == 44 and all(len(t) == 3 and t <= V for t in T)
assert all(len(g) == 3 for g in G)
reached = {0}
for _ in G:
    reached.update(*(G[i] for i in reached))
assert reached == set(range(44))
assert all(sum(set(e) <= t for t in T) == 2 for e in E)
for i in V:
    ring = [t - {i} for t in T if i in t]
    covered = set(ring[0])
    for _ in ring:
        covered.update(*(e for e in ring if e & covered))
    assert len(covered) == len(ring)
assert len(V) - len(E) + len(T) == 2
counts = census(G)
assert counts == {2: 674, 3: 56, 4: 203, 5: 2, 6: 4}
print('Cycle counts of complementary 2-factors and multiplicities:', counts)

# Root the patch. Each new tip is fresh, with an ordered depth over a rim side.
stack = [F]
depth = {F: 0}
insertions = []
old = set(T[F])
branches = {e: {e} for e in edges(T[F])}
branch_of = {}
for j in order[1:]:
    i, = [v for v in G[j] if v in stack]
    x, = T[j] - T[i]
    a, b = T[j] & T[i]
    assert x not in old
    old.add(x)
    depth[j] = depth[i] + 1
    branch_of[j] = tuple(sorted((a, b))) if i == F else branch_of[i]
    branches[branch_of[j]].update(edges(T[j]))
    insertions.append((j, x, a, b, depth[j]))
    stack.append(j)
for branch in branches.values():
    sites = set().union(*(set(e) for e in branch))
    assert branch == {e for e in E if set(e) <= sites}
assert old == V and set(stack) == patch and len(stack) == N - 2
assert sum(j in patch for i in patch for j in G[i]) == 2 * (len(patch) - 1)
walls = set().union(*(edges(T[i]) for i in patch))
diags = E - walls
assert len(walls) == 2 * N - 3 and len(diags) == N - 3
h = max(depth.values())
assert h == 10
D = 2 ** h
q = {A: (0, 0), B: (D, 0), C: (0, D)}
for j, x, a, b, d in insertions:
    q[x] = tuple((i + k) // 2 for i, k in zip(q[a], q[b]))
assert len(set(q.values())) == N
for j, x, a, b, d in insertions:
    assert all(2 * u == v + w for u, v, w in zip(q[x], q[a], q[b]))
for j, t in enumerate(T):
    if j not in patch:
        assert area(*(q[i] for i in t))
for a, b in diags:
    assert all(area(q[a], q[b], q[i]) for i in V - {a, b})

# The limit cap is the sum of concave creases along all complementary diagonals.
g = {i: sum(min(0, area(q[a], q[b], q[i])) for a, b in diags) for i in V}
z = {i: D * g[i] - ((D - x - y) * g[A] + x * g[B] + y * g[C])
     for i, (x, y) in q.items()}
assert all(z[i] > 0 for i in V - T[F]) and not any(z[i] for i in T[F])


def build(r):
    # Positions are scaled throughout the projected plane by r**h.
    m = r ** h
    pos = {v: tuple(m * t for t in q[v]) for v in T[F]}
    for j, x, a, b, d in insertions:
        v, = [i for i in T[F] if area(q[a], q[b], q[i]) != 0]
        t = r ** (d - 1)
        pos[x] = tuple((m - t) * u + t * w for u, w in zip(q[x], q[v]))
    L = max(z.values()) + 1
    P = {i: (L * pos[i][0], L * pos[i][1], L * z[i], L - z[i]) for i in V}
    P[N] = (0, 0, -L, 1)
    return pos, P


def verify(pos, P):
    for j, t in enumerate(T):
        signs = [orient(P, t, u) for u in V - t]
        assert min(signs) > 0 or max(signs) < 0
        assert ((orient(P, t, N) * signs[0] < 0) == (j == F))
        assert orient(P, t, N)
    for e in edges(T[F]):
        t = {*e, N}
        signs = [orient(P, t, u) for u in V - t]
        assert min(signs) > 0 or max(signs) < 0
    assert all(area(pos[a], pos[b], pos[c]) for a, b, c in combinations(V, 3))
    free = set()
    for a, b in E - edges(T[F]):
        x, y = [next(iter(t - {a, b})) for t in T if {a, b} <= t]
        assert area(pos[a], pos[b], pos[x]) * area(pos[a], pos[b], pos[y]) < 0
        s = area(pos[x], pos[y], pos[a]) * area(pos[x], pos[y], pos[b])
        assert s != 0
        if s < 0:
            free.add((a, b))
    assert free == diags
    for i in V:
        x, y, z0, w = P[i]
        L = -P[N][2]
        assert w > 0 and x * L == pos[i][0] * (z0 + L * w)
        assert y * L == pos[i][1] * (z0 + L * w)
    for _, x, a, b, _ in insertions:
        for w in V - {x, a, b}:
            if tuple(sorted((w, x))) in E:
                signs = [area(pos[u], pos[v], pos[x]) for u, v in ((a, b), (b, w), (w, a))]
                assert min(signs) > 0 or max(signs) < 0
    assert {j for j, t in enumerate(T) if not edges(t) & free} == patch


pos, P = build(4096)
verify(pos, P)
assert -P[N][2] == 2772439041
print("Stacked supports and projection verified. M =", -P[N][2])
print("All projected triples are noncollinear. Free edges:", len(diags))

# A two-tree witness. Every potential row has a free side to a doubly protected host.
X = {2, 3, 4, 5, 7, 11, 13, 14, 15, 19, 23}
Y = {0, 1, 6, 8, 9, 10, 12, 17, 18, 20, 21}
U = V - X - Y
assert X.isdisjoint(Y) and U == {16, 22} and {A, B} <= X
tree_neighbors = {}
for K, label in ((X, "X"), (Y, "Y")):
    E0 = {e for e in E if set(e) <= K}
    component = {min(K)}
    for _ in K:
        component.update(*(set(e) for e in E0 if not component.isdisjoint(e)))
    assert component == K and len(E0) == len(K) - 1
    for u in U:
        S = {v for v in K if tuple(sorted((u, v))) in E}
        assert not S or sum(set(e) <= S for e in E0) == len(S) - 1
        tree_neighbors[u, label] = S
rows = set()
for i, t in enumerate(T):
    assert not t <= U
    if t & X and t & Y or len(t & U) == 2:
        continue
    rows.add(i)
    e, = edges(t) & {e for e in E if set(e) <= X or set(e) <= Y}
    j, = [j for j in G[i] if set(e) <= T[j]]
    assert e in diags and T[j] & X and T[j] & Y
    assert {23: 18, 28: 34, 41: 40, 42: 37}[i] == j
assert rows == {23, 28, 41, 42}
print('Two protected trees verified with possible omissions', sorted(rows))

# Verify a single exchange that works simultaneously for all three choices
# of two prescribed lateral triangles at F. Each list is a cycle in G - {41}.
CYCLES = {
    2: [7, 13, 12, 18, 23, 28, 35, 36, 29, 30, 24, 19, 25, 31,
         37, 42, 43, 38, 39, 40, 34, 27, 33, 32, 26, 22, 17, 11,
         10, 4, 1, 5, 6, 2, 0, 3, 9, 15, 16, 21, 20, 14,
         8],
    8: [7, 2, 6, 5, 1, 0, 3, 8, 14, 20, 21, 16, 15, 9,
         4, 10, 11, 17, 22, 26, 32, 33, 27, 34, 40, 39, 38, 43,
         42, 37, 31, 25, 19, 24, 30, 29, 36, 35, 28, 23, 18, 12,
         13],
    13: [7, 2, 6, 12, 13, 19, 24, 18, 23, 28, 35, 36, 29, 30,
         37, 42, 43, 38, 31, 25, 32, 33, 39, 40, 34, 27, 22, 26,
         20, 21, 17, 11, 5, 1, 0, 3, 9, 4, 10, 16, 15, 14,
         8],
}
assert set(CYCLES) == set(G[F])
assert T[40] & T[41] == {19, 23} and (19, 23) in diags


@cache
def validate_mesh(cells):
    """Check each distinct mesh in the original coordinates, including volume."""
    assert len(set(map(frozenset, cells))) == len(cells)
    seen = {}
    for cell in cells:
        assert len(cell) == 4
        for a in cell:
            f = frozenset(cell - {a})
            s = orient(P, sorted(f), a)
            assert s != 0
            seen.setdefault(f, []).append(s > 0)
    expected = set(T) - {T[F]} | {frozenset((*e, N)) for e in edges(T[F])}
    assert {f for f, signs in seen.items() if len(signs) == 1} == expected
    for f, signs in seen.items():
        if len(signs) == 1:
            assert all((orient(P, sorted(f), u) > 0) == signs[0] for u in V | {N} if u not in f)
        else:
            assert sorted(signs) == [False, True]
    assert sum(volume(cell) for cell in cells) == cone_volume
    for u, v in combinations(cells, 2):
        assert certified_intersection(u, v), (u, v)


# Integer coordinates in one common scale, computed only for pairwise separation.
common_den = lcm(*(P[i][3] for i in P))
xyz = {i: tuple(a * (common_den // w) for a in (x, y, z0)) for i, (x, y, z0, w) in P.items()}


def minus(i, j):
    return tuple(a - b for a, b in zip(xyz[i], xyz[j]))


def normal(e, f):
    a, b, c = minus(*e)
    d, u, v = minus(*f)
    return b * v - c * u, c * d - a * v, a * u - b * d


def volume(cell):
    """Six times the unsigned volume in the common integer scale."""
    a, b, c, d = cell
    return abs(sum(u*v for u, v in zip(normal((a, d), (b, d)), minus(c, d))))


cone_volume = sum(volume((*t, N)) for t in T if t != T[F])


def candidate_axes(u, v):
    for t in (u, v):
        for a, b, c in combinations(t, 3):
            yield normal((a, b), (a, c))
    for e in combinations(u, 2):
        for f in combinations(v, 2):
            yield normal(e, f)


def certified_intersection(u, v):
    """Separating supports successively restrict the possible intersection."""
    common = u & v
    left, right = u.copy(), v.copy()
    for n in candidate_axes(u, v):
        h = {i: sum(a * b for a, b in zip(n, xyz[i])) for i in u | v}
        if max(h[i] for i in u) <= min(h[i] for i in v):
            s, t = max(h[i] for i in u), min(h[i] for i in v)
        elif max(h[i] for i in v) <= min(h[i] for i in u):
            s, t = max(h[i] for i in v), min(h[i] for i in u)
        else:
            continue
        if s < t:
            return not common
        left = {i for i in left if h[i] == s}
        right = {i for i in right if h[i] == s}
        if left == common or right == common:
            return True
    return False


def lift(cycle, skip, exchanges):
    """Expand each designated host along its two used nonshared sides."""
    assert cycle[0] == F and len(set(cycle)) == len(cycle)
    assert set(cycle) == set(range(44)) - set(exchanges.values())
    assert all(j in G[i] for i, j in zip(cycle, cycle[1:] + cycle[:1]))
    assert {cycle[1], cycle[-1]} == set(G[F]) - {skip}
    cells = []
    for k in range(1, len(cycle)):
        i = cycle[k]
        if i not in exchanges:
            cells.append(set(T[i]) | {N})
            continue
        m = exchanges[i]
        diagonal = T[i] & T[m]
        assert tuple(sorted(diagonal)) in diags
        a, = diagonal & T[cycle[k - 1]]
        b, = diagonal - {a}
        c, = T[i] - diagonal
        d, = T[m] - diagonal
        assert b in T[cycle[(k + 1) % len(cycle)]]
        cells.extend([{N, a, c, d}, {a, b, c, d}, {N, b, c, d}])
    assert all(len(a & b) == 3 for a, b in zip(cells, cells[1:]))
    assert T[cycle[1]] & T[F] | {N} <= cells[0]
    assert T[cycle[-1]] & T[F] | {N} <= cells[-1]
    assert len(cells) == 43 + len(exchanges)
    mesh = frozenset(map(frozenset, cells))
    assert len(mesh) == len(cells)
    validate_mesh(mesh)
    return mesh


common_meshes = [lift(c, k, {40: 41}) for k, c in CYCLES.items()]
assert all(x == common_meshes[0] for x in common_meshes)
print('One exchange, one 44-cell mesh, all three contact pairs verified.')

# A second cycle illustrates the use of neighboring omissions in the tree test.
row_cycle = [7, 13, 12, 18, 24, 19, 25, 31, 37, 30, 29, 36, 35, 41, 43, 38,
             39, 40, 34, 27, 33, 32, 26, 22, 17, 11, 10, 4, 1, 5, 6, 2, 0,
             3, 9, 15, 16, 21, 20, 14, 8]
for i, j in zip(row_cycle, row_cycle[1:] + row_cycle[:1]):
    assert not (T[i] & T[j] <= X or T[i] & T[j] <= Y)
row_mesh = lift(row_cycle, 2, {18: 23, 34: 28, 37: 42})
assert len(row_mesh) == 46 and validate_mesh.cache_info().misses == 2
print("Both meshes have the original cone volume. All cell intersections certified.")
print('Adjacent omissions 23 and 28, with 42, verified in a 46-cell traversal.')
