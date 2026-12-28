"""Exact rational instances for the sharp length-three bound, using only Python."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
from intervals import Formula
import sys


def face(*vs):
    return tuple(sorted(vs))


def edges(t):
    return tuple(combinations(t, 2))


def dual(faces):
    inc = defaultdict(list)
    for i, t in faces.items():
        for e in edges(t):
            inc[e].append(i)
    assert all(len(L) == 2 for L in inc.values())
    adj = {i: {} for i in faces}
    for e, (i, j) in inc.items():
        adj[i][j] = adj[j][i] = e
    assert all(len(L) == 3 for L in adj.values())
    return adj


# Ten-site map and unperturbed homogeneous coordinates from
# "Corner assignments, cycles in cubic plane graphs and marked tetrahedralizations".
SMALL = {i: face(*map(int, t)) for i, t in enumerate(
    "012 023 034 045 051 156 167 172 273 378 389 394 495 596 698 687".split())}
BASE = [(x, y, 50, w) for x, y, w in zip(
    [0, 24, 50, 0, 5, 10, 14, 21, 9, 7],
    [0, -12, 0, -50, -18, -15, -26, -24, -35, -27],
    [100, 86, 100, 100, 90, 87, 87, 88, 91, 89])]
GOOD = [0, 4, 3, 12, 13, 5, 6, 7, 8, 9, 15, 14, 10, 11, 2]
BAD = [0, 7, 6, 5, 13, 12, 3, 2, 11, 10, 14, 15, 9, 8]


def gadget_tests():
    a = dual(SMALL)

    @lru_cache(None)
    def walks(u, end, mask):
        if u == end:
            return int(not mask)
        return sum(walks(v, end, mask ^ (1 << v))
                   for v in a[u] if (mask >> v) & 1)

    def count(s, t):
        return walks(s, t, (1 << 16) - 1 - (1 << s) - 2)

    assert [count(0, 2), count(8, 2), count(0, 8)] == [4, 2, 0]
    for path, skipped in [(GOOD, {1}), (BAD, {1, 4})]:
        assert len(set(path)) == len(path) and set(path) == set(SMALL) - skipped
        assert all(j in a[i] for i, j in zip(path, path[1:]))
    assert 4 not in a[1]


def determinant3(a, b, c):
    return (a[0] * (b[1]*c[2] - b[2]*c[1])
            - a[1] * (b[0]*c[2] - b[2]*c[0])
            + a[2] * (b[0]*c[1] - b[1]*c[0]))


def plane(a, b, c):
    def omit(v, i):
        return v[:i] + v[i+1:]
    return tuple((-1)**(i+1) * determinant3(omit(a, i), omit(b, i), omit(c, i))
                 for i in range(4))


def dot(a, b):
    return sum(u*v for u, v in zip(a, b))


def det(a, b, c, d):
    return dot(plane(a, b, c), d)


def xyz(v):
    return tuple(Q(a, v[3]) for a in v[:3])


def row(v):
    a, b, c = map(Q, v)
    w = a.denominator*b.denominator*c.denominator
    raw = (int(w*a), int(w*b), int(w*c), w)
    g = gcd(*raw)
    return tuple(z//g for z in raw)


def combine(vec, weights):
    return tuple(sum(t*z for t, z in zip(weights, coord)) for coord in zip(*vec))


def center(rows):
    return combine(list(map(xyz, rows)), [Q(1, len(rows))]*len(rows))


def scale(point, t):
    return tuple(t*z for z in point)


def bary(basis, v):
    d = det(*basis)
    assert d
    return tuple(Q(det(*basis[:i], v, *basis[i+1:])*b[3], d*v[3])
                 for i, b in enumerate(basis))


def support(P, faces, p=None, opening=None):
    """Every requested triangle must be a strict support. Optionally test stacking."""
    assert len(faces) == 2*len(P)-4
    for key, f in faces.items():
        h = plane(*(P[i] for i in f))
        vals = (dot(h, w) for i, w in enumerate(P) if i not in f)
        d = next(vals)
        if not d or any(z*d <= 0 for z in vals):
            return False
        if p is not None and dot(h, p)*d*(1 if key != opening else -1) <= 0:
            return False
    return True


def prism(k):
    m = 5*k+2
    cx, cy = Q(m-1, 2), Q((m-1)*(2*m-1), 6)
    P = [row((i-cx, i*i-cy, 0)) for i in range(m)]
    P.extend([(0, 0, 1, 1), (0, 0, -1, 1)])
    faces = {(j, i): face(i, (i+1) % m, m+j) for i in range(m) for j in (0, 1)}
    assert support(P, faces)
    order = [(0, i) for i in range(m)] + [(1, i) for i in reversed(range(m))]
    center_of = {}
    for s in range(3, m-1, 5):
        for t in ((0, s-1), (0, s+1), (1, s)):
            center_of[t] = (0, s)
    assert len(center_of) == 3*k
    return P, faces, center_of, order


def insert(k):
    P0, initial, center_of, order = prism(k)
    graph = dual(initial)
    local = {i: bary([BASE[j] for j in (0, 2, 3, 1)], BASE[i])
             for i in set(range(10))-{0, 2, 3}}
    assert all(a[3] > 0 for a in local.values())
    new, path, maps = {}, [], {}
    next_id = len(P0)
    for j, t in enumerate(order):
        if t not in center_of:
            new[t] = initial[t]
            path.append(t)
            continue
        incoming, outgoing = order[j-1], order[(j+1) % len(order)]
        compulsory = graph[t][center_of[t]]
        first = graph[t][incoming if incoming != center_of[t] else outgoing]
        a, = set(first) & set(compulsory)
        b, = set(first) - {a}
        c, = set(compulsory) - {a}
        M = {0: a, 2: b, 3: c}
        for u in sorted(local):
            M[u] = next_id
            next_id += 1
        maps[t] = M
        for i, tri in SMALL.items():
            if i != 1:
                new[t, i] = face(*(M[u] for u in tri))
        if outgoing == center_of[t]:
            use = GOOD
        elif incoming == center_of[t]:
            use = GOOD[::-1]
        else:
            use = BAD
        path.extend((t, i) for i in use)
    g = dual(new)
    assert all(b in g[a] for a, b in zip(path, path[1:]+path[:1]))
    assert len(set(path)) == len(path) == len(new)-k
    missed = set(new)-set(path)
    assert all(set(g[t]) <= set(path[1:]) for t in missed)
    for e in range(0, 100, 2):
        P = P0.copy()
        for t, M in maps.items():
            tri = [P[M[u]] for u in (0, 2, 3)]
            z = center(tri)
            basis = list(map(xyz, tri)) + [scale(z, 2)]
            for u in sorted(local):
                h = local[u]
                q = combine(basis, h)
                a = Q(1, 1+(2**e)*h[3])
                assert M[u] == len(P)
                P.append(row(combine([z, q], [1-a, a])))
        if support(P, new):
            assert len(P) == 26*k+4 and len(new) == 52*k+4
            return P, new, path, e
    raise AssertionError("cap scale exhausted")


def open_pair(p, a, b, c, d):
    if det(p, a, b, c)*det(p, a, b, d) >= 0:
        return False
    r, s, t = det(c, d, p, a), det(c, d, a, b), det(c, d, b, p)
    return r*s > 0 and r*t > 0


def stack(P, faces, path):
    root = path[0]
    tri = [P[v] for v in faces[root]]
    z = center(tri)
    for e in range(0, 140, 2):
        p = row(scale(z, 1+Q(1, 2**e)))
        if support(P, faces, p, root):
            break
    else:
        raise AssertionError("apex scale exhausted")
    projected, depth = [], []
    for w in P:
        a, b, c, d = bary([p]+tri, w)
        depth.append(1-a)
        assert depth[-1] > 0
        projected.append((c/(1-a), d/(1-a)))
    D = dual(faces)
    tip = {t: len(P)+j for j, t in enumerate(t for t in faces if t != root)}
    expanded = {root: faces[root]}
    for t in tip:
        for a, b in edges(faces[t]):
            expanded[t, (a, b)] = face(a, b, tip[t])
    def length(edge):
        i, j = edge
        q = sum((a-b)**2 for a, b in zip(projected[i], projected[j]))
        return isqrt((q.numerator << 192)//q.denominator)
    centers = []
    for t in tip:
        f = faces[t]
        w = [length(set(f)-{a})/depth[a] for a in f]
        assert min(w) > 0
        centers.append(combine([xyz(P[a]) for a in f], [u/sum(w) for u in w]))
    links = [(tip[t], tip[s], *edge) for t in tip for s, edge in D[t].items()
             if s in tip and tip[t] < tip[s]]
    for b in range(0, 200, 4):
        Q0 = P+[row(scale(q, 1+Q(1, 2**b))) for q in centers]
        if support(Q0, expanded, p, root):
            if all(open_pair(p, Q0[i], Q0[j], Q0[s], Q0[t]) for s, t, i, j in links):
                return Q0+[p], expanded, tip, (e, b), len(links)
    raise AssertionError("tip scale exhausted")


def verify_mesh(P, expanded, f, order):
    p = len(P)-1
    wanted = set(expanded.values())-{expanded[f]}
    wanted.update(face(p, *e) for e in edges(expanded[f]))
    assert support(P, dict(enumerate(wanted)))
    assert len(set(map(lambda q: face(*q), order))) == len(order)
    owners = defaultdict(list)
    def volume(t):
        v = [P[i] for i in t]
        d = abs(det(*v))
        assert d
        return Q(d, v[0][3]*v[1][3]*v[2][3]*v[3][3])
    for t in order:
        for v in t:
            owners[face(*(set(t)-{v}))].append(v)
    assert {a for a, b in owners.items() if len(b)==1} == wanted
    for a, b in owners.items():
        assert len(b) <= 2
        if len(b) == 2:
            h = plane(*(P[i] for i in a))
            assert dot(h, P[b[0]])*dot(h, P[b[1]]) < 0
    assert sum(map(volume, order)) == sum(
        volume((*t, p)) for key, t in expanded.items() if key != f)
    assert all(len(set(a)&set(b)) == 3 for a, b in zip(order, order[1:]))


def shortened(P, faces, path, tip, G):
    """Replace each missed fan and one visited group by an eight-cell interval."""
    root, p = path[0], len(P)-1
    changes = {}
    for missed in set(faces)-set(path):
        for host in G[missed]:
            common = G[host][missed]
            t, = set(faces[host])-set(common)
            u, = set(faces[missed])-set(common)
            c,d = tip[host],tip[missed]
            for a,b in (common, common[::-1]):
                if open_pair(P[p],P[a],P[b],P[c],P[d]) and open_pair(
                        P[p],P[a],P[c],P[d],P[t]):
                    changes[host] = (a,b,c,d,t,u)
                    break
            if host in changes:
                break
        else:
            raise AssertionError(("No second flip", missed))
    order = []
    for i in range(1,len(path)):
        f = path[i]
        before, after = G[f][path[i-1]], G[f][path[(i+1)%len(path)]]
        if f not in changes:
            middle, = set(edges(faces[f]))-{before,after}
            order.extend((p,tip[f],*e) for e in [before,middle,after])
            continue
        a,b,c,d,t,u = changes[f]
        cells = [(p,a,d,t),(p,a,d,u),(p,b,d,u),(p,b,c,d),
                 (a,b,c,d),(a,c,d,t),(p,c,d,t),(p,b,c,t)]
        if before != face(a,t):
            assert before == face(b,t)
            cells = cells[::-1]
        order.extend(cells)
    return order


def separation(k, faces, expanded, path):
    D = dual(expanded)
    root = path[0]
    nb = set()
    for s in range(3, 5*k+1, 5):
        groups = {(0,s)} | {t for t in faces if t[0] in ((0,s-1),(0,s+1),(1,s))}
        assert len(groups) == 46
        core = {v for v in expanded if v != root and v[0] in groups}
        assert len(core) == 138
        closed = core | {w for v in core for w in D[v] if w != root}
        assert not closed & set(D[root])
        assert not closed & nb
        assert not nb & {w for v in closed for w in D[v]}
        nb.update(closed)


def instance(k):
    assert support(BASE, SMALL)
    P, faces, path, capscale = insert(k)
    P, expanded, tip, scales, links = stack(P, faces, path)
    root = path[0]
    G, present = dual(faces), set(path)
    p = len(P)-1
    order = []
    flips = 0
    cycle = [root]
    for j in range(1, len(path)):
        t = path[j]
        inn = G[t][path[j-1]]
        out = G[t][path[(j+1) % len(path)]]
        u, = set(G[t]) - {path[j-1], path[(j+1) % len(path)]}
        mid = G[t][u]
        c = tip[t]
        cycle.extend([(t, inn), (t, mid), (t, out)])
        order.append((p, c, *inn))
        if u in present:
            order.append((p, c, *mid))
        else:
            d = tip[u]
            a, = set(inn) & set(mid)
            b, = set(out) & set(mid)
            assert open_pair(P[p], P[a], P[b], P[c], P[d])
            order.extend([(p, a, c, d), (a, b, c, d), (p, b, c, d)])
            flips += 1
        order.append((p, c, *out))
    assert set(G[root][path[1]]) | {p} <= set(order[0])
    assert set(G[root][path[-1]]) | {p} <= set(order[-1])
    assert flips == 3*k and len(order) == 159*k+9 and len(P) == 78*k+8
    verify_mesh(P, expanded, root, order)
    separation(k, faces, expanded, path)
    two = shortened(P, faces, path, tip, G)
    assert len(two) == 158*k+9
    assert set(G[root][path[1]]) | {p} <= set(two[0])
    assert set(G[root][path[-1]]) | {p} <= set(two[-1])
    verify_mesh(P, expanded, root, two)
    left, right = G[root][path[1]], G[root][path[-1]]
    y, = set(left) & set(right)
    x, = set(left) - {y}
    z, = set(right) - {y}
    opened = {e for t in faces for e in edges(faces[t])} - set(edges(faces[root]))
    model = Formula(expanded, (x,y,z), opened)
    assert model.witness(cycle) == (3*k,k)
    print(f"cnf variables={model.num} clauses={len(model.clauses)}")
    print(f"k={k} vertices={len(P)} cells={len(order)} flips={flips} "
          f"two_round_cells={len(two)} links={links} binary_exponents={(capscale, *scales)}")


if __name__ == "__main__":
    gadget_tests()
    for k in map(int, sys.argv[1:] or [1, 2]):
        assert k > 0
        instance(k)
