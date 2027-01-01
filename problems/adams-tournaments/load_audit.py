"""Second counts for the reversal tables. See loads.py --audit.

Special cycles are counted directly as cyclic orders, using the Paley
path totals from load-packing.cpp. This route never uses counts with a
fixed pair of labels in the large parts.
"""
from collections import Counter
from itertools import combinations, permutations, product
from functools import cache

from load_cases import encode, decode, BITS


def verify_small(direct, g, paths):
    n = len(g)
    pairs = {(i, j) for i, row in enumerate(g) for j in range(n) if row >> j & 1}
    for _ in range(len(pairs)):
        i, j, *profile = map(int, next(direct).split())
        pairs.remove((i, j))
        assert tuple(profile[::2]) == paths[j][i][3:]
        assert tuple(profile[1::2]) == paths[i][j][3:]
    assert not pairs


def paley(packed, p):
    h = [[0]*(p+1) for _ in range(4)]
    c = [0]*(p+1)
    h[0][0] = 1
    seen = set()
    for line in packed.splitlines():
        q, t, z, *a = map(int, line.split())
        if q != p:
            continue
        assert t not in seen and len(a) == 3
        seen.add(t)
        c[t] = z
        for j in (1, 2, 3):
            h[j][t] = a[j-1]
    assert seen == set(range(1, p+1))
    assert h[2][2] == p*(p-1) and h[3][3] == p*(p-1)*(p-2)
    return c, h


def audit_blocks(packed, p, read):
    c, h = paley(packed, p)
    sq = {i*i % p for i in range(1, p)}
    for a in (1, 2, 3):
        assert encode(h[a]) == read(a, 0, 0)
        for i in range(1, a+1):
            assert p*read(a, i, 0) == len(sq)*encode(h[a])
            assert p*read(a, 0, i) == (p-len(sq))*encode(h[a])
        for i in range(1, a):
            assert p*(p-1)*read(a, i+1, i) == len(sq)*(p-len(sq))*encode(h[a])
    assert encode([t*z for t, z in enumerate(c)]) == sum(
        read(1, 0, 0, i, j) for i in range(p) for j in range(p) if (i-j) % p in sq)


def audit_large(packed, p, w, graph, paths):
    """Count labelled cycles, and bound every competitor of 0 -> 1."""
    c, h = paley(packed, p)
    n = 5+2*p
    denom = p*(p-1)
    t = (p-1)//2

    @cache
    def lists(a, start, end):
        # If both restrictions apply, start is in a t-set and end
        # outside it. A singleton cannot serve. Among distinct ordered
        # pairs, regularity gives the same fraction on both orbits.
        out = []
        for length, count in enumerate(h[a]):
            if start and end:
                f, r = divmod((count if length > 1 else 0)*t*(p-t), denom)
            elif start or end:
                f, r = divmod(count*(t if start else p-t), p)
            else:
                f, r = count, 0
            assert not r
            out.append(f)
        return encode(out)

    internal = [encode([max(0, i-a)*z for i, z in enumerate(h[a])])
                for a in range(4)]
    unrestricted = [encode(y) for y in h]

    def one_orientation(flip):
        # Index the arc directions from the mask rows alone.
        def arc(i, j):
            return bool(graph[i] >> j & 1) ^ (flip and {i, j} == {0, 1})

        cycle = 2*encode(c)
        mass = 0
        bounds = Counter({"B": denom*encode(c), "C": denom*encode(c)})
        for size in range(1, 6):
            for labels in combinations(range(5), size):
                for tail in permutations(labels[1:]):
                    order = labels[:1]+tail
                    edges = list(zip(order, order[1:]+order[:1]))
                    # 0 direct. 1 B only. 2 C only. 3 B then C.
                    options = []
                    for i, j in edges:
                        a = [0] if arc(i, j) else []
                        if i >= 2 and (j < 2 or j == w):
                            a.append(1)
                        if j >= 2 and (i < 2 or i == w):
                            a.append(2)
                        if i >= 2 and j >= 2:
                            a.append(3)
                        options.append(a)
                    for slots in product(*options):
                        a = sum(r & 1 for r in slots)
                        b = sum(r >> 1 for r in slots)
                        before = after = 0
                        if w in order:
                            at = order.index(w)
                            before, after = slots[at-1], slots[at]
                        q = lists(a, after in (1, 3), before == 1)
                        v = lists(b, before in (2, 3), after == 2)
                        s = BITS*size
                        val = (q*v) << s
                        cycle += val
                        for (i, j), r in zip(edges, slots):
                            if not r:
                                if {i, j} == {0, 1}:
                                    mass += val
                                else:
                                    bounds[i, j] += denom*val
                        if flip:
                            continue
                        # Ignore restrictions on exactly one large part.
                        # Each fixed internal arc gets at most 1/binom(p,2)
                        # of its steps, a specified end at most 1/p per slot.
                        bounds["B"] += (2*internal[a]*v) << s
                        bounds["C"] += (2*internal[b]*q) << s
                        one = ((p-1)*unrestricted[a]*v) << s
                        two = ((p-1)*unrestricted[b]*q) << s
                        for (i, j), r in zip(edges, slots):
                            if r & 1:
                                bounds[i, "B"] += one
                            if r == 1:
                                bounds["B", j] += one
                            if r >> 1:
                                bounds["C", j] += two
                            if r == 2:
                                bounds[i, "C"] += two
                            if r == 3:
                                bounds["B", "C"] += one
        return decode(cycle, n), decode(mass, n), [decode(x, n) for x in bounds.values()]

    old, loss, bounds = one_orientation(False)
    new, gain, _ = one_orientation(True)
    assert loss == paths[1][0] and gain[3:] == paths[0][1][3:]
    arcs = [(i, j) for i in range(n) for j in range(n) if graph[i] >> j & 1]
    for l in range(3, n+1):
        assert l*old[l] == sum(paths[j][i][l] for i, j in arcs)
        assert new[l]-old[l] == gain[l]-loss[l]
        if p == 19:
            limit = max(sum(row[l:]) for row in bounds)
            assert 100*limit < 96*denom*sum(loss[l:])
            assert (sum(gain[l:]) > sum(loss[l:]) if w == 2
                    else sum(gain[l:]) < sum(loss[l:]))
    return old, new
