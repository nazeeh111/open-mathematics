"""Independent exact replay of the costs and traversals in angular-turns.tex."""

from itertools import combinations
from fractions import Fraction as Q
from collections import Counter, defaultdict
from functools import lru_cache
import pieces as g
from angular import trees

a, b = g.a, g.b


def pairs(L):
    return combinations(L, 2)


def triples(L):
    return combinations(L, 3)


def edge_flags(labels, port):
    """Read actual facet incidences at the three specified terminal faces."""
    out = {}
    for s, F in port.items():
        (c,) = [i for i, T in enumerate(labels) if set(F) <= set(T)]
        out[s] = c
    return out


def adjacent(T, U):
    return len(set(T) & set(U)) == 3


def ham(G, src, dst, allowed=None):
    # Exact Hamilton path search. In a contracted block a prescribed pair
    # of external neighbors must admit an internal traversal.
    @lru_cache(None)
    def visit(prev, i, mask):
        if i == dst:
            return not mask
        for j in G[i]:
            if mask >> j & 1:
                if allowed is not None and not allowed(prev, i, j):
                    continue
                if visit(i, j, mask ^ (1 << j)):
                    return True
        return False

    return visit(-1, src, ((1 << len(G)) - 1) ^ (1 << src))


def linked(tri, P):
    n = len(tri)
    G = [set() for _ in range(n + len(P) - 1)]

    def add(i, j):
        G[i].add(j)
        G[j].add(i)

    A = defaultdict(list)
    for i, t in enumerate(tri):
        for e in pairs(t):
            A[e].append(i)
    steps = {e: i + n for i, e in enumerate(zip(P, P[1:]))}
    for e, T in A.items():
        if e in steps:
            for i in T:
                add(i, steps[e])
        elif len(T) == 2:
            add(*T)
    for j in range(n, len(G) - 1):
        add(j, j + 1)
    return G


def bad_block():
    T = g.UP + g.LOW
    E = {e for t in T for e in pairs(t)}

    def links(W):
        if W[-1] == 9:
            yield W
        else:
            for p, q in sorted(E):
                if p == W[-1]:
                    yield from links(W + [q])

    cnt = 0
    for W in links([0]):
        G = linked(T, W)
        assert not ham(G, 13, len(G) - 1)
        cnt += 1
    assert cnt == 19
    print("Original ten-site disk. All nineteen links lack the through path.")


def local_truths():
    # First recover allowed transitions in one unmodified or changed block.
    opts = {}
    for on in [False, True]:
        T = g.block(0)
        if on:
            u, v, w = g.exchange(T[6:8])
            T[6:8] = [u, v]
            T.append(w)
        P = edge_flags(T, {"L": (a, b, 0), "R": (a, b, 9), "U": (a, 0, 9)})
        G = [[j for j, Y in enumerate(T) if adjacent(X, Y)] for X in T]
        opts[on] = {t for t in g.TURNS if ham(G, P[t[0]], P[t[1]])}
        assert opts[on] == set(g.CHANGED if on else g.BASE)
        for t in opts[on]:
            check_paths(set(T), [g.route(0, on, t)], t, P, T)

    # Recover the table for all 32 independent local choices. Keep the
    # connector cells, contract each block and impose its actual options.
    costs = {}
    for bits in range(32):
        T = [t for i in range(4) for t in g.block(9 * i)] + g.roof(0)
        for (i, u), q in g.switches(1):
            if bits >> u & 1:
                for t in q:
                    T.remove(t)
                T += g.exchange(q)
        ports = {"L": (a, b, 0), "R": (a, b, 36), "U": (a, 0, 36)}
        port_ids = edge_flags(T, ports)
        connectors = g.roof(0)
        if bits & 16:
            connectors = [connectors[1]] + g.exchange((connectors[0], connectors[2]))
        G = [set() for _ in range(4 + len(connectors) + 2)]

        def add(i, j):
            G[i].add(j)
            G[j].add(i)

        for i, j in pairs(range(len(connectors))):
            if adjacent(connectors[i], connectors[j]):
                add(i + 4, j + 4)
        tags = [{} for _ in range(4)]
        for i in range(4):
            U = (a, 9 * i, 9 * i + 9)
            q = edge_flags(connectors, {"U": U})["U"] + 4
            add(i, q)
            tags[i][q] = "U"
            if i > 0:
                add(i - 1, i)
                tags[i - 1][i] = "R"
                tags[i][i - 1] = "L"

        def allowed(j, i, h):
            if i >= 4:
                return True
            letters = {tags[i][j], tags[i][h]}
            return any(set(t) == letters for t in opts[bool(bits >> i & 1)])

        out = {"L": 0, "R": 3, "U": 4 + edge_flags(connectors, {"U": ports["U"]})["U"]}
        current = set()
        for turn in g.TURNS:
            x, y = len(G) - 2, len(G) - 1
            for v, p in zip((x, y), turn):
                z = out[p]
                add(v, z)
                if z < 4:
                    tags[z][v] = p
            if ham(G, x, y, allowed):
                current.add(turn)
                check_paths(set(T), [g.group(0, bits, turn)], turn, port_ids, T)
            for v, p in zip((x, y), turn):
                z = out[p]
                G[z].remove(v)
                G[v].clear()
        for j in (1, 2, 3):
            for R in combinations(sorted(current), j):
                costs[R] = min(costs.get(R, 9), bits.bit_count())
    for n in (1, 2, 3):
        for r in combinations(g.TURNS, n):
            val = 1 if n == 1 else 4 if n == 3 else 2 if "LR" not in r else 3
            assert costs[tuple(sorted(r))] == val
    print("All 32 group choices. Minimum costs", costs)


def check_paths(T, C, t, P, labels):
    assert Counter(X for A in C for X in A) == Counter(T)
    for A in C:
        assert A and all(adjacent(X, Y) for X, Y in zip(A, A[1:]))
    assert C[0][0] == labels[P[t[0]]] and C[0][-1] == labels[P[t[1]]]


def delta(h, i, j, k):
    return (k - j) * (h[i] - h[j]) + (j - i) * (h[k] - h[j])


def wall(k, flat, P, top):
    # Rational equalities for the simultaneous 5k joins, with the polygon
    # unsplit in the flat case. The infinitesimal resolution is in the proof.
    M = 10**9 + (36 * k) ** 6
    W = 9 * (M + 16)
    y = [Q(P[i][2], P[i][0]) for i in range(36 * k + 1)]
    z = [Q(P[i][3], P[i][0]) for i in range(36 * k + 1)]
    f = [x + t for x, t in zip(y, z)]
    h = f.copy()
    sw = {}
    for (j, u), q in g.switches(k):
        assert all(X[0] == a for X in q)
        sw[frozenset(q)] = (j, u)
        U = tuple(sorted(set().union(*q)))
        assert len(U) == 5
        coeff = {
            U[:l] + U[l + 1 :]: (-1) ** l * g.det(P, U[:l] + U[l + 1 :])
            for l in range(5)
        }
        assert all(coeff[t] * coeff[s] < 0 for t in q for s in g.exchange(q))
        c, v = [-delta(z, *C[1:]) / delta(f, *C[1:]) for C in q]
        if u == 4:
            d = (c / v - 1) / 2
            assert 0 < d < Q(1, 10)
            for i in range(19):
                h[36 * j + i] -= d * W * min(i, 18 - i) / 9
        else:
            d = 8 * (c - v) / (c + v)
            assert 0 < d < 1
            h[36 * j + 9 * u + 8] += d
    assert all(delta(h, i - 1, i, i + 1) > 0 for i in range(1, 36 * k))
    assert len(sw) == 5 * k and len(set().union(*sw)) == 10 * k
    ties = set()
    topcells = {(a, 36 * l, 36 * i, 36 * r) for l, i, r in top}
    for pole, H in ((a, z), (b, y)):
        side = {
            (l, r): (o, l, i, r)
            for o, l, i, r in g.origin(k, top)
            if o == pole and l >= 0
        }

        def value(T):
            return -delta(h, *T[1:]) / delta(H, *T[1:])

        for T in side.values():
            s = value(T)
            assert s > 0
            _, l, i, r = T
            for e in ((l, i), (i, r)):
                if e not in side:
                    continue
                U = side[e]
                v = value(U)
                assert s >= v
                if flat and T in topcells and U in topcells:
                    assert s == v
                elif s == v:
                    ties.add(frozenset((T, U)))
    assert ties == set(sw)


def support(k, flat, P, top, full):
    E = g.boundary(k, top)
    Z = set(range(0, 36 * k + 1, 36))
    assert len(E) == 2 * len(P) - 4
    assert set(Counter(e for t in E for e in pairs(t)).values()) == {2}
    if full:
        for t in E:
            z = Z if flat and set(t) <= Z else set()
            signs = set()
            for i in set(P) - set(t):
                d = g.det(P, t + (i,))
                if i in z:
                    assert not d
                else:
                    assert d
                    signs.add(d > 0)
            assert len(signs) == 1
        assert all(P[i][0] + P[i][2] + P[i][3] > 0 for i in P)
    return E


def cost_and_incidence(k, flat, P, B, T, r):
    assert len(T) == 92 * k - 1 + r and sum(min(t) >= 0 for t in T) == r
    used = Counter()
    S = set()
    for t in T:
        assert len(set(t)) == 4 and tuple(sorted(t)) == t
        d = g.det(P, t)
        assert d
        S.update(e for e in pairs(t) if e[0] >= 0)
        for i in range(4):
            F = t[:i] + t[i + 1 :]
            used[F] += (-1) ** i * (1 if d > 0 else -1)
    fc = Counter(f for t in T for f in triples(t))
    assert all(v in (1, 2) for v in fc.values())
    assert (
        {F for F, v in used.items() if v} == B == {f for f, n in fc.items() if n == 1}
    )
    for t in B:
        S.difference_update(pairs(t))
    if flat:
        S.difference_update(pairs(range(0, 36 * k + 1, 36)))
    assert len(S) == r


def global_check(k, flat, top, full=True):
    P = g.rows(k, flat)
    B = support(k, flat, P, top, full)
    wall(k, flat, P, top)
    faces = {"L": (a, b, 0), "R": (a, b, 36 * k), "U": (a, 0, 36 * k)}

    def check(bits, paths, t, cost):
        assert sum(v.bit_count() for v in bits) == cost
        T = g.mesh(k, top, bits)
        cost_and_incidence(k, flat, P, B, T, cost)
        labels = sorted(T)
        check_paths(T, paths, t, edge_flags(labels, faces), labels)

    # Independently propagate colors, then read requests from the colors
    # missing on the sides of the chain of groups.
    turns = set(g.TURNS)
    colors = {0: "UR", k: "LU"}
    while len(colors) < k + 1:
        previous = len(colors)
        for l, i, r in top:
            if l in colors and r in colors:
                (colors[i],) = turns - {colors[l], colors[r]}
        assert len(colors) > previous
    for i in range(k):
        (t,) = turns - {colors[i], colors[i + 1]}
        assert {g.tree(k, top, q)[i] for q in g.TURNS} == turns
        assert g.tree(k, top, t)[i] == "LR"
    for t in g.TURNS:
        n = g.tree(k, top, t).count("LR")
        assert n == k - 2 * list(colors.values()).count(t) + (t != "LR")
    if top == g.topfan(k):
        assert [g.tree(k, top, t).count("LR") for t in g.TURNS] == [
            k % 2,
            1 - k % 2,
            k - 1,
        ]
    for n in [1, 2, 3]:
        for S in combinations(g.TURNS, n):
            bits = g.optimal_bits(k, top, S)
            if n == 1:
                cost = k
            elif n == 3:
                cost = 4 * k
            else:
                (t,) = set(g.TURNS) - set(S)
                cost = 3 * k - g.tree(k, top, t).count("LR")
            for t in S:
                check(bits, [g.tree(k, top, t, bits)], t, cost)
    if top == g.topfan(k):
        for r in range(k + 1):
            bits, paths = g.covers(k, r)
            assert len(paths) == 1 + (k - r + 1) // 2
            check(bits, paths, "LR", r)
        print(
            "Verified",
            k,
            "groups in",
            ("flat" if flat else "general"),
            "position, all sets of marks and budgets.",
        )


if __name__ == "__main__":
    bad_block()
    local_truths()
    for k in [4, 5, 8]:
        for flat in [False, True]:
            global_check(k, flat, g.topfan(k))
    for k in [4, 5]:
        best = {t: 10 * k for t in g.TURNS}
        for top in trees(0, k):
            for t in g.TURNS:
                bits = g.optimal_bits(k, top, set(g.TURNS) - {t})
                best[t] = min(best[t], sum(v.bit_count() for v in bits))
            if set(top) != set(g.topfan(k)):
                global_check(k, True, top, False)
        assert best == {"LR": 2 * k + 2, "LU": 2 * k + 1, "UR": 2 * k + 1}
        print(
            "All",
            len(trees(0, k)),
            "triangulations on the polygon with",
            k + 1,
            "vertices checked.",
        )
