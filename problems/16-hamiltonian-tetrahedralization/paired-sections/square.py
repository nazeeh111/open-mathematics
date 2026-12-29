"""All contacts at the vertices inserted over a perfect matching."""

from collections import Counter, defaultdict
from itertools import combinations, chain
import geometry as g
from check import support, oracle, check_path, local_signs


def squares(U, centers):
    owner = {}
    cycles = {}
    for c in sorted(centers):
        E = {tuple(v for v in t if v != c): t for t in U if c in t}
        assert len(E) == 4
        start = min(min(e) for e in E)
        ring = [start]
        while len(ring) < 4:
            ring.append(min(j for e in E if ring[-1] in e for j in e if j not in ring))
        cycle = []
        for p, q in zip(ring, ring[1:] + ring[:1]):
            e = g.key(p, q)
            cycle.append(E[e])
            owner[c, E[e]] = e
        cycles[c] = cycle
    assert set(chain(*cycles.values())) == U
    incident = defaultdict(list)
    for (c, t), e in owner.items():
        incident[e].append(c)
    assert all(len(s) == 2 for s in incident.values())
    return cycles, owner, incident


def crossing(H, t, u):
    V = sorted(set(t) | set(u))
    C = {
        tuple(V[:j] + V[j + 1 :]): (-1) ** j * g.det(H, tuple(V[:j] + V[j + 1 :]))
        for j in range(5)
    }
    others = [s for s in C if s not in (t, u)]
    return others if all(C[s] * C[w] < 0 for s in (t, u) for w in others) else None


def visit(P, U, data, c, chosen):
    cycles, owner, inc = data
    E = [owner[c, t] for t in cycles[c]]
    missing = [e for e in E if e not in chosen]
    common = set(missing[0]) & set(missing[1])
    flip = None
    if common:
        (corner,) = common
        cuts = {e for e in inc if corner in e}
    else:
        a, b = chosen[0]
        cuts = {e for e in inc if (a in e) ^ (b in e)}
        (flip,) = [v for v in inc[chosen[0]] if v != c]
    act = {
        t: [j for j, f in enumerate(seq) if owner[t, f] not in cuts]
        for t, seq in cycles.items()
    }
    assert all(len(z) in (2, 4) for z in act.values())
    assert {t for t, s in act.items() if len(s) == 2 and abs(s[0] - s[1]) == 2} == (
        {c, flip} if flip != None else set()
    )
    # Edges of the dual of the quadrangulation are represented by
    # their common sides. Choose smoothings and merge circuits.
    half = {}
    pieces = {}
    for t, sequence in cycles.items():
        ring = [owner[t, u] for u in sequence]
        if len(act[t]) == 4:
            pieces[t] = [(ring[0], ring[1]), (ring[2], ring[3])]
        else:
            pieces[t] = [tuple(ring[j] for j in act[t])]

    def components():
        bars = defaultdict(list)
        for t, pairs in pieces.items():
            for u, v in pairs:
                bars[u].append(v)
                bars[v].append(u)
                half[t, u] = v
                half[t, v] = u
        mark = {}
        for z in bars:
            if z in mark:
                continue
            Q = [z]
            mark[z] = z
            for x in Q:
                for y in bars[x]:
                    if y not in mark:
                        Q.append(y)
                        mark[y] = z
        return mark

    while True:
        M = components()
        if len(set(M.values())) == 1:
            break
        for t, U0 in pieces.items():
            if len(U0) == 2 and M[U0[0][0]] != M[U0[1][0]]:
                (x, y), (p, q) = U0
                pieces[t] = [(y, p), (q, x)]
                break
        else:
            raise AssertionError("Components disconnected")

    def section(t, a, b):
        ring = [owner[t, u] for u in cycles[t]]
        A = [g.key(c, *u) for u in cycles[t]]
        i, j = ring.index(a), ring.index(b)
        if len(act[t]) == 4:
            return [A[i], A[j]]
        if t != flip:
            d = 1 if (i - j) % 4 == 1 else -1
            return [A[(i + r * d) % 4] for r in range(4)]
        for h in range(4):
            z = (h + 1) % 4
            L = crossing(P, A[h], A[z])
            if L is not None:
                break
        else:
            raise AssertionError("No strict exchange")
        path = [x for s, x in enumerate(A) if s not in [h, z]] + L

        def search(Q, remaining):
            if not remaining:
                return Q if {c, *b} <= set(Q[-1]) else []
            for x in remaining:
                if Q and len(set(Q[-1]) & set(x)) != 3:
                    continue
                if not Q and not {c, *a} <= set(x):
                    continue
                w = search(Q + [x], remaining - {x})
                if w:
                    return w

        R = search([], set(path))
        assert R
        return R

    seq = []
    v = c
    e = chosen[0]
    while True:
        (t,) = [z for z in inc[e] if z != v]
        if t == c:
            break
        f = half[t, e]
        seq.extend(section(t, e, f))
        e = f
        v = t
    assert (
        e == chosen[1]
        and set(g.key(c, *chosen[0])) <= set(seq[0])
        and set(g.key(c, *chosen[1])) <= set(seq[-1])
    )
    assert len(seq) == 2 * len(P) - 8 + (flip is not None)
    return seq


def verify(k, all_centers):
    P, T, U, G, M, L, K, params = g.family(k, True)
    n = 9 * k + 2
    assert len(P) == n
    D, side = oracle(P)
    upper = support(P, U, D, side, n)
    support(P, T, D, side, n - len(M))
    local_signs(P[: n - len(M)], G)
    assert g.extra_signs(P, G, M, L)
    data = squares(U, set(L.values()))
    a = Counter()
    for c in list(L.values())[:: 1 if all_centers else max(1, len(L) // 4)][
        : None if all_centers else 4
    ]:
        for chosen in combinations([data[1][c, t] for t in data[0][c]], 2):
            seq = visit(P, U, data, c, chosen)
            check_path(P, D, seq, upper, [seq])
            H = set(seq)
            r = sum(not set(pair) <= H for pair in K.values())
            assert 3 * len(seq) + 20 * (1 + r) >= 55 * k
            a[len(seq)] += 1
    print(
        "Full matching",
        k,
        n,
        "orders by size",
        dict(a),
        "dyadic exponents",
        params[:2],
        flush=True,
    )


if __name__ == "__main__":
    for k in (8, 12):
        verify(k, k == 8)
