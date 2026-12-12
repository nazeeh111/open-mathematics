"""Check the interval moves against literal simple cycles and saved basins.

Run with Python 3.10 or later and assertions enabled. A small tournament
tests the operations when a choice exists. The separate large test uses
the bounds of the theorem without a quadratic adjacency array.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Assertions are required")
root = Path(__file__).resolve().parent
chain_tools = run_path(str(root / "chain-transfer.py"))
profile, longest = (chain_tools[k] for k in ("profile", "longest"))


def pairs(C):
    return zip(C, C[1:]+C[:1])


def canon(C, s=None):
    i = C.index(min(C) if s is None else s)
    return C[i:]+C[:i]


def words(n):
    for size in range(2, n+1):
        for v in combinations(range(n), size):
            for body in permutations(v[1:]):
                yield (v[0],)+body


def gaps(C, X):
    data = {}
    for i in canon(C, next(i for i in C if i in X)):
        if i in X:
            src = i
            data[src] = []
        else:
            data[src].append(i)
    return data


def erase(C, letters):
    return tuple(z for z in C if z not in letters)


def mark_data(C, X, p, t, d):
    near = {x for x in X if abs(p[x]-t) <= 32*d}
    costs = set()
    protected = set()
    old = {}
    G = gaps(C, X)
    for i, j in pairs(tuple(G)):
        if i in near or j in near or p[i] < t < p[j]:
            costs.add(i)
        if G[i]:
            protected.update([G[i][0], G[i][-1]])
            for letter in G[i]:
                old[letter] = i
                if abs(p[letter]-t) <= 19*d:
                    assert i in costs
    assert len(costs) <= 4*len(near)
    return protected, old


def inverse(shortened, used, old, X, p, C):
    data = gaps(shortened, X)
    for a in used:
        if a in old:
            data[old[a]].append(a)
    rebuilt = tuple(v for x in data for v in (x, *sorted(data[x], key=p.get)))
    assert canon(rebuilt) == canon(C)


def covers(p, f, e, shift=0):
    x, w = f
    A, B = p[w], p[x]
    r = Q(B-A, 3)
    return any(p[e[1]] <= lo+shift and hi-shift <= p[e[0]]
               for lo, hi in [(A, A+r), (B-r, B)])


def choose(p, t, backwards):
    return max(backwards, key=lambda e: (p[e[0]]-p[e[1]] -
               Q(max(abs(p[i]-t) for i in e), 4), -e[0], -e[1]))


def slots(C, X, p, t, d, named, T, pool):
    protected, old = mark_data(C, X, p, t, d)
    avoid = protected | set(named)

    def bridges(i, j):
        return sorted((a for a in pool if a not in avoid and
                       abs(p[a]-t) <= 19*d and T(i, a) and T(a, j)), key=p.get)
    return bridges, old


def good_bad(C, e, X, p, t, d, H, T, pool, counts, f=None, sample=False):
    """C starts at the old tail and ends at the old head."""
    y, z = e
    u, v = C[1], C[-2]
    assert C[0] == y and C[-1] == z
    J, old = slots(C, X, p, t, d, (y, z, u, v), T, pool)
    if p[z]+H <= p[u] and p[v]+H <= p[y]:
        counts["good"] += 1
        for a in J(z, u):
            for b in J(v, y):
                if a == b:
                    continue
                out = (y, z, a) + erase(C[1:-1], (a, b)) + (b,)
                validate(out, T)
                # The rooted output fixes the two bridge letters.
                out = canon(canon(out), y)
                assert out[1] == z and out[2] == a and out[-1] == b
                short = (y,) + out[3:-1] + (z,)
                inverse(short, (a, b), old, X, p, C)
                counts["good-outputs"] += 1
                counts["good-reused"] += int(a in old or b in old)
                if sample:
                    return
    else:
        first = p[u] < p[z]+H
        kept = (y, u) if first else (v, z)
        if f:
            assert covers(p, f, e) and covers(p, f, kept, H)
        counts["direct" if len(C) == 2 else "first" if first else "last"] += 1
        candidates = J(z, y)
        for size in range(1, len(candidates)+1):
            for moved in combinations(candidates, size):
                out = erase(C, moved) + moved
                validate(out, T)
                assert kept in pairs(out)
                # Give the inverse only the retained step, size and branch.
                rooted = canon(canon(out), kept[0])
                if first:
                    word, short = rooted[-size:], rooted[:-size]
                else:
                    word = rooted[2:2+size]
                    short = rooted[2+size:] + rooted[:2]
                assert (short[0], short[-1]) == e and word == moved
                inverse(short, word, old, X, p, C)
                counts["bad-outputs"] += 1
                counts["bad-reused"] += int(any(i in old for i in moved))
                counts["max-subset"] = max(size, counts["max-subset"])
                if sample:
                    break


def validate(C, T):
    assert 3 <= len(C) == len(set(C)) and all(T(i, j) for i, j in pairs(C))


def lower(C, f, X, p, t, d, T, pool, counts, sample=False):
    x, w = f
    A, B = p[w], p[x]
    if any(covers(p, f, e) for e in pairs(C)):
        return
    case = (x in C, w in C)
    if case == (False, False):
        for k in [A+d/6, B-d/6]:
            if any(p[z] <= k < p[y] for y, z in pairs(C)):
                break
        else:
            return
    if case == (True, True):
        C = canon(C, x)
        pos = C.index(w)
        P = C[1:pos]
        assert p[P[0]] > B-d/3 and p[P[-1]] < A+d/3 and len(P) >= 2
        k = (A+B)/2
        targets = [(s, h) for s, h in zip(C[pos:], C[pos+1:]+(x,)) if p[s] <= k < p[h]]
        assert targets
        for s, h in targets:
            J, old = slots(C, X, p, t, d, (s, h, x, w, P[0], P[-1]), T, pool)
            for a in J(s, P[0]):
                for b in J(P[-1], h):
                    if a == b:
                        continue
                    word = (a, b)
                    cut = C.index(s)+1
                    out = ((x,)+erase(C[pos:cut], word)+(a,)+erase(P, word)
                           +(b,)+erase(C[cut:], word))
                    validate(out, T)
                    out = canon(canon(out), x)
                    i, j = out.index(a), out.index(b)
                    assert 2 <= i < j < len(out)
                    short = (x,)+out[i+1:j]+out[1:i]+out[j+1:]
                    inverse(short, word, old, X, p, C)
                    counts["both"] += 1
                    counts["both-reused"] += int(any(i in old for i in word))
                    counts["both-equality"] += int(p[s] == k)
                    if sample:
                        return
        return
    if case == (False, False):
        for s, h in pairs(C):
            if p[s] <= k < p[h]:
                break
        J, old = slots(C, X, p, t, d, (s, h, x, w), T, pool)
        for a in J(s, x):
            for b in J(w, h):
                if a == b:
                    continue
                order = canon(C, h)
                out = (x, w, b)+erase(order, (a, b))+(a,)
                validate(out, T)
                out = canon(canon(out), x)
                short = out[3:-1]
                inverse(short, (out[-1], out[2]), old, X, p, C)
                counts["neither"] += 1
                if sample:
                    return
        return
    which = "tail" if x in C else "head"
    C = canon(C, x if x in C else w)
    y, z = (w, C[1]) if x in C else (C[-1], x)
    J, old = slots(C, X, p, t, d, (x, w, y, z), T, pool)
    for a in J(y, z):
        body = erase(C[1:], (a,))
        out = (x, w, a)+body if x in C else (x, w)+body+(a,)
        validate(out, T)
        out = canon(canon(out), x)
        short = (x,)+out[3:] if x in C else out[1:-1]
        assert a == (out[2] if x in C else out[-1])
        inverse(short, (a,), old, X, p, C)
        counts[which] += 1
        if sample:
            return


def small():
    n = 5
    edges = tuple(combinations(range(n), 2))
    universe = list(words(n))
    stats = Counter()
    for code in range(1 << len(edges)):
        rows = [0]*n
        for j, (a, b) in enumerate(edges):
            if code >> j & 1:
                a, b = b, a
            rows[a] |= 1 << b
        T = lambda i, j: rows[i] >> j & 1
        cycles, inputs = [], {}
        for C in universe:
            bad = [(a, b) for a, b in pairs(C) if not T(a, b)]
            if not bad:
                cycles.append(C)
            if len(bad) == 1:
                z, y = bad[0]
                inputs.setdefault((y, z), []).append(canon(C, y))
        if not cycles:
            continue
        chain = longest(rows)
        X, p, _ = profile(rows, chain)
        p = {i: Q(r) for i, r in p.items()}
        t = Q(3, 4)
        backwards = [e for e in inputs if p[e[0]] > p[e[1]]]
        f = choose(p, t, backwards)
        d = p[f[0]]-p[f[1]]
        for e in backwards:
            losses = sum(e in pairs(C) for C in cycles)
            after = sum(len(C) >= 3 and all((not T(i, j) if {i, j} == set(e)
                        else T(i, j)) for i, j in pairs(C)) for C in universe)
            assert after == len(cycles)-losses+len(inputs[e])-1
            stats["flips"] += 1
            if covers(p, f, e):
                for C in inputs[e]:
                    good_bad(C, e, X, p, t, d, d/12, T, chain, stats, f)
        for C in cycles:
            lower(C, f, X, p, t, d, T, chain, stats)
    print("Order 5", *[f"{a}={stats[a]}" for a in sorted(stats)])


def basins():
    for g, total, change in run_path(str(root/"dense-cuts.py"))["basins"]():
        chain = longest(g)
        X, p, _ = profile(g, chain)
        p = {i: Q(r) for i, r in p.items()}
        ranks = sorted(set(p.values()))
        grid = [(a+b)/2 for a, b in zip(ranks, ranks[1:])]
        def density(t):
            return max(Q(i+1, r) for i, r in enumerate(sorted(abs(p[u]-t) for u in X)))
        t = min(grid, key=lambda a: (density(a), a))
        backwards = [e for e in change if p[e[0]] > p[e[1]]]
        f = choose(p, t, backwards)
        d = p[f[0]]-p[f[1]]
        K = sum(abs(p[z]-t) <= 32*d for z in X)
        M = int(d//(12*24*K))
        assert density(t) > Q(1, 24576) and M == 0
        F = sorted(e for e in backwards if covers(p, f, e))
        print("Basin", len(g), "total", total, "midpoints", len(grid), "cut", t,
              "density", density(t), "maximum", *f, "span", d, "delta", change[f])
        print("Interval set", len(F), "decreasing", sum(change[e] < 0 for e in F),
              "sum", sum(change[e] for e in F), "minimum", min(change[e] for e in F))
        stats = Counter()
        T = lambda i, j: (g[i] >> j) & 1
        for e in F:
            y, z = e
            for C in [(y, z)]+[(y, u, z) for u in range(len(g)) if T(y, u) and T(u, z)]:
                good_bad(C, e, X, p, t, d, d/12, T, chain, stats, f, True)
        print("Available moves", *[f"{a}={stats[a]}" for a in sorted(stats)])


def admissible():
    # Vertex i, 1 <= i <= m, has coordinate i-1/2. Pivot ranks
    # give the exact incidence cuts. All exceptional arcs are pivot pairs.
    m = 12*192*2**14
    w, x, u, v, z, left, right, b = range(m+1, m+9)
    ranks = {w: 0, x: m, u: 11*m//12, v: m//12, z: m//2,
             left: 0, right: m, b: m//6}
    X = set(ranks)
    H = 24*len(X)
    M = m//(12*H)
    t = Q(5*m, 12)+Q(1, 4)
    flipped = {(x, w), (x, u), (u, v), (v, w), (x, left), (right, w),
               (z, b), (x, b), (b, w)}
    # The ties are oriented left -> w and x -> right.
    assert all(ranks[i] > ranks[j] for i, j in flipped)
    D = max(Q(i+1, r) for i, r in enumerate(sorted(abs(t-a) for a in ranks.values())))
    # log(n) < 27 follows already from n < 2^27 and log 2 < 1.
    assert m+len(X) < 2**27 and D**2*24576**2*27 < 1
    assert 12*M*H == m
    pool = (1, m, m//6+1, m//6+3, m//6+5, m//6+7, m//2-3, m//2-1,
            m//2+2, m//2+4, m//2+6, m//2+8, m//2+10)
    p = {i: Q(a) for i, a in ranks.items()}
    p.update({i: Q(2*i-1, 2) for i in pool})
    def T(i, j):
        if i == j:
            return False
        if (i, j) in flipped or (j, i) in flipped:
            return (i, j) in flipped
        if p[i] == p[j]:
            return (i, j) in {(left, w), (x, right)}
        return p[i] < p[j]

    # The cycle w -> chain -> x -> w covers all letters. Every
    # remaining pivot both sends to and receives from that set.
    assert T(x, w) and T(w, 1) and T(m, x)
    for a in X-{x, w}:
        assert any(T(a, i) for i in (x, w, 1, m))
        assert any(T(i, a) for i in (x, w, 1, m))
    f = choose(p, t, flipped)
    assert f == (x, w)
    assert not covers(p, f, (u, v), (M-1)*H)
    assert covers(p, f, (u, v), M*H)
    stats = Counter()
    for C in [(x, w), (x, left, w), (x, u, right, w),
              (x, b, w), (x, u, v, w),
              (x, u, v, *pool[2:6], z, b, w)]:
        assert len(set(C)) == len(C)
        assert all(T(i, j) for i, j in zip(C, C[1:]))
        good_bad(C, f, X, p, t, Q(m), H, T, pool, stats, f)
    for C in [(x, u, v), (w, u, v), (x, u, v, w, z),
              (x, u, v, w, *pool[5:11]), (u, v, z)]:
        validate(C, T)
        assert any(i in (x, w) for i in C) or any(covers(p, f, e, M*H) for e in pairs(C))
        lower(C, f, X, p, t, Q(m), T, pool, stats)
    print("Admissible chain", m, "pivots", len(X), "density", D, "iterations", M)
    print("Moves", *[f"{a}={stats[a]}" for a in sorted(stats)])
    assert all(stats[k] for k in ("good-reused", "direct", "first", "last",
               "tail", "head", "both", "both-reused", "both-equality", "neither"))


if __name__ == "__main__":
    small()
    basins()
    admissible()
