"""Check the finite coefficient arrays and lift them to actual tilings."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, prod

from audit_baxter_grids import corners, direct_permutation, expand, require
from baxter_grids import Plan, realize
from baxter_orders import counts, lift, partitions, pattern_counts, polynomial


def compositions(total, n):
    for cuts in combinations(range(total + n - 1), n - 1):
        p = (-1, *cuts, total + n - 1)
        yield tuple(p[i + 1] - p[i] - 1 for i in range(n))


def signature(arrays):
    """A signed corner table for each actual orientation and phase."""
    groups = {(u, v, x % u, y % v) for x, y, w, h, u, v in arrays}
    return tuple(
        sorted(
            (
                key,
                tuple(
                    sorted(
                        corners(
                            [
                                g[:4]
                                for g in arrays
                                if (g.w, g.h, g.x % g.w, g.y % g.h) == key
                            ]
                        ).items()
                    )
                ),
            )
            for key in groups
        )
    )


def physical(plan, patterns, stats):
    k = plan.K
    allsets = set()
    labels = set()
    for alpha, beta in patterns:
        # Compute allowable spacings directly as the first positive
        # solution of the physical endpoint congruences, without omega.
        def required(order, period, wall):
            t = 0
            for i in (*order, k + 1):
                r = i * period % plan.P
                z = (t - r) // plan.P + 1
                t = r + z * plan.P
            return (wall - t) // plan.P

        J = required(alpha, plan.C, plan.W - plan.s)
        L = required(beta, plan.D, plan.H + plan.t)
        if min(J, L) < 0:
            continue
        records = tuple(partitions(alpha, beta))
        for p in compositions(J, k + 1):
            for q in compositions(L, k + 1):
                keys = {}
                for gamma, boxes, key in records:
                    G = lift(plan, alpha, beta, boxes, p, q)
                    require(len(G) == plan.count)
                    for x, y, w, h, u, v in G:
                        require((u, v) in ((plan.a, plan.b), (plan.b, plan.a)))
                        require(0 <= x < x + w <= plan.W and 0 <= y < y + h <= plan.H)
                        require(w % u == h % v == 0)
                    require(sum(g.n for g in G) == plan.n)
                    delta = corners([g[:4] for g in G])
                    require(len(delta) == 4 * k + 4)
                    holes = []
                    for (x, y), c in delta.items():
                        if (
                            c == -1
                            and 0 < x < plan.W
                            and 0 < y < plan.H
                            and x % plan.b == 0
                            and (y + plan.t) % plan.a == 0
                        ):
                            holes.append((x, y, plan.s, plan.t))
                    require(len(holes) == k)
                    require(
                        corners([g[:4] for g in G] + holes)
                        == corners([(0, 0, plan.W, plan.H)])
                    )
                    require(tuple(sorted(G)) not in allsets)
                    allsets.add(tuple(sorted(G)))
                    mark = signature(G)
                    labels.add(mark)
                    require(keys.setdefault((gamma, key), mark) == mark)
                    stats["records physically lifted"] += 1
                require(len(keys) == len(set(keys.values())))
    require(counts(plan, patterns) == (len(labels), len(allsets)))
    stats["distinct physical layouts"] += len(labels)


def dp_staircases(k):
    """Independent number of minimum partitions of an occupied cell set."""

    @lru_cache(None)
    def rec(mask):
        if not mask:
            return (0, 1)
        i = (mask & -mask).bit_length() - 1
        _y, x = divmod(i, k)
        best = k * k + 1
        n = 0
        for w in range(1, k - x + 1):
            line = ((1 << w) - 1) << i
            if line & mask != line:
                break
            rest = mask
            while rest & line == line:
                rest -= line
                j, s = rec(rest)
                if j + 1 < best:
                    best, n = j + 1, s
                elif j + 1 == best:
                    n += s
                line <<= k
        return best, n

    return rec


def staircase_replay(stats):
    for m in range(2, 8):
        dp = dp_staircases(m)
        for p in permutations(range(m)):
            if not direct_permutation(p):
                continue
            masks = Counter()
            for i, j in enumerate(p):
                for l in range(m):
                    if j == l:
                        continue
                    masks[l > j, i > p.index(l)] |= 1 << (i * m + l)
            out = realize(m + 1, 2 * m + 1, p)
            d = prod(
                comb(2 * len(z.strips), len(z.strips)) // (len(z.strips) + 1)
                for z in out.stairs
            )
            require(sum(dp(v)[0] for v in masks.values()) == 2 * (m - 1))
            require(prod(dp(v)[1] for v in masks.values()) == d)
            stats["permutations with separate partition counts"] += 1
        dp.cache_clear()


def main():
    stats = Counter()
    staircase_replay(stats)
    print(dict(stats), flush=True)
    expected = [None, (2, 2), (6, 12), (22, 108), (92, 1206)]
    for k in range(1, 5):
        patterns = pattern_counts(k)
        same = tuple(range(1, k + 1))
        require(patterns[same, same] == expected[k])
        if k == 4:
            rev = 1, 3, 2, 4
            require(patterns[rev, rev] == (4, 10))
            require(len(patterns) == 2)
        else:
            require(len(patterns) == 1)
        S = Plan(k + 2, k + 3, k)
        physical(S, patterns, stats)
        print(k, polynomial(S, patterns), counts(S, patterns), flush=True)
        if k <= 3:
            V = Plan(2 * k + 3, 4 * k + 4, k, 1, 1, 2, 2)
            physical(V, patterns, stats)
            P = set()
            for p in permutations(range(k + 1)):
                if direct_permutation(p):
                    for x in compositions(1, k + 1):
                        for y in compositions(1, k + 1):
                            F = realize(V.a, V.b, p, x, y, 2, 2)
                            P.add(expand(F.arrays))
            require(counts(V, patterns)[0] == len(P))
            stats["height-two gap layouts expanded"] += len(P)
        giant = Plan(k + 2, k + 3, k, 1 << 4096, 1 << 2048)
        F, G = counts(giant, patterns)
        require(G >= F > 0)
        stats["largest evaluation bits"] = G.bit_length()
    print(dict(stats))
    print("PASS")


if __name__ == "__main__":
    main()
