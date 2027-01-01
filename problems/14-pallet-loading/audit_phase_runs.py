"""Independent normal-form minima and checks against physical kernel layouts."""

from collections import Counter
from heapq import heappop, heappush
from itertools import groupby, product

if not __debug__:
    raise RuntimeError("Assertions required")
import waste_kernel as wk


def runs(w):
    return sum(1 for _ in groupby(w))


def price(b, u, v):
    return int(u % b != v % b)


def abstract():
    alphabet = range(3)
    words = [w for j in range(7) for w in product(alphabet, repeat=j)]
    stats = Counter()
    for b in range(1, 5):
        # DP by final length, permitting insertion only.
        best = {(): 0}
        for w in words[1:]:
            costs = []
            for i in range(len(w)):
                for j in range(i + 1, len(w) + 1):
                    if w[j - 1] != w[i]:
                        break
                    costs.append(best[w[:i] + w[j:]] + price(b, 0, j - i))
            best[w] = min(costs)
            assert runs(w) + 1 <= 2 * (best[w] + len(w) // b)
            stats["sharp"] += int(runs(w) + 1 == 2 * (best[w] + len(w) // b))
        # Separate shortest path over substitutions of every length in the cap.
        dist = {(): 0}
        queue = [(0, ())]
        while queue:
            c, w = heappop(queue)
            if c != dist[w]:
                continue
            for i in range(len(w) + 1):
                for j in range(i, len(w) + 1):
                    if j > i and w[j - 1] != w[i]:
                        break
                    for x in alphabet if i == j else [w[i]]:
                        for v in range(7 - len(w) + j - i):
                            t = w[:i] + (x,) * v + w[j:]
                            cost = price(b, j - i, v)
                            assert best[t] <= best[w] + cost
                            stats["arbitrary rewrites"] += 1
                            if dist.get(t, 100) > c + cost:
                                dist[t] = c + cost
                                heappush(queue, (dist[t], t))
        assert dist == best
        stats["word minima"] += len(words)
    print("abstract", dict(stats), flush=True)


def cost(z, x, l, r):
    # Reconstruct each gap separately, tracking edits of the two words.
    a, b = z.a, z.b
    keep = [g for g in l if g.x + g.w > x]
    assert keep == [g for g in r if g.x < x]
    costA = costB = 0
    y = 0
    for f in keep + [None]:
        end = f.y if f else z.H
        source = [g for g in l if y <= g.y < end]
        dest = [g for g in r if y <= g.y < end]
        assert all(g.x % g.w == x % g.w for g in source + dest)
        holes0 = end - y - sum(g.h for g in source)
        holes1 = end - y - sum(g.h for g in dest)
        assert min(holes0, holes1) >= 0
        i, j = sum(g.h == a for g in source), sum(g.h == b for g in source)
        u, v = sum(g.h == a for g in dest), sum(g.h == b for g in dest)
        assert a * i + b * j + holes0 == a * u + b * v + holes1
        ca, cb = price(b, i, u), price(a, j, v)
        assert max(ca, cb) <= holes0 + holes1
        costA += ca
        costB += cb
        stats["gaps"] += 1
        stats["charged projections"] += ca + cb
        stats["unpaid nonidentity projections"] += int(i != u and not ca) + int(
            j != v and not cb
        )
        stats["proper insertions"] += int(i == 0 < u) + int(j == 0 < v)
        stats["proper deletions"] += int(i > 0 == u) + int(j > 0 == v)
        if f:
            y = f.y + f.h
    return costA, costB


stats = Counter()


def physical(z, plan, name):
    assert wk.check_grids(z, plan)
    alltiles = [
        wk.Grid(x + i * w, y + j * h, w, h, 1, 1)
        for x, y, w, h, n, m in plan
        for i, j in product(range(n), range(m))
    ]
    words = lambda L: tuple(tuple(g.x % g.w for g in L if g.h == h) for h in (z.a, z.b))
    cols = [
        sorted((g for g in alltiles if g.x <= x < g.x + g.w), key=lambda g: g.y)
        for x in range(z.W)
    ]
    gaps = [z.H - sum(g.h for g in c) for c in cols]
    assert sum(gaps) == z.waste
    assert all(runs(w) <= 1 for c in [cols[0], cols[-1]] for w in words(c))
    cp = [(0, 0)]
    D = 0
    q = z.H // (z.a * z.b)
    for x, C in enumerate(cols):
        D += gaps[x]
        if x:
            a, b = cost(z, x, cols[x - 1], C)
            prev = cp[-1]
            cp.append((prev[0] + a, prev[1] + b))
            # Every reachable hybrid taken from this complete packing.
            for y in range(z.H + 1):
                if any(g.x < x and g.y < y < g.y + g.h for g in C):
                    continue
                if any(g.y < y < g.y + g.h for g in C):
                    continue
                new = [g for g in C if g.y < y]
                old = [g for g in cols[x - 1] if g.y + g.h > y]
                H = sum(g.h for g in new + old)
                assert H <= z.H + max(z.a, z.b)
                spent = D - gaps[x] + y - sum(g.h for g in new)
                assert sum(map(runs, words(new + old))) + 4 * gaps[0] <= 2 * q + 8 * spent + 8
                stats["partial columns"] += 1
                stats["clipped old tiles"] += int(bool(old) and old[0].y < y)
        A, B = words(C)
        assert max(cp[-1]) + gaps[0] + gaps[x] <= 2 * D
        assert runs(A) + runs(B) + 4 * (gaps[0] + gaps[x]) <= 2 * q + 8 * D + 2
        for w, b, c in zip((A, B), (z.b, z.a), cp[-1]):
            assert runs(w) <= 2 * (c + len(w) // b) + 1
        stats["full columns"] += 1
    for x, C in enumerate(cols):
        assert sum(map(runs, words(C))) + 2 * (gaps[0] + gaps[-1]) <= 2 * q + 4 * z.waste + 2
        for w, b, c, total in zip(words(C), (z.b, z.a), cp[x], cp[-1]):
            assert runs(w) <= 2 * (min(c, total - c) + len(w) // b) + 1
    if name == "example":
        assert [words(C) for C in cols] == [
            ((0,), (0,)),
            ((0,), (0,)),
            ((0, 2), ()),
            ((2,), (1,)),
            ((2,), (1,)),
        ]
        assert cp == [(0, 0), (0, 0), (1, 1), (2, 2), (2, 2)]
    stats[name] += 1


def boards():
    z = wk.Instance(5, 5, 2, 3, 4)
    physical(
        z,
        [(0, 0, 3, 2, 1, 1), (3, 0, 2, 3, 1, 1), (2, 3, 3, 2, 1, 1), (0, 2, 2, 3, 1, 1)],
        "example",
    )
    # Ordinary zero-cost replacements on a board with two complete tile grids.
    physical(
        wk.Instance(12, 12, 2, 3, 24), [(0, 0, 3, 2, 2, 6), (6, 0, 2, 3, 3, 4)], "full refill"
    )
    for W, H in product(range(5, 12), range(4, 9)):
        for a, b in [(2, 3), (2, 5), (3, 4)]:
            n, t = divmod(W * H, a * b)
            if n < 1 or t > 3:
                continue
            z = wk.Instance(W, H, a, b, n)
            plan = wk.solve_core(z)
            if plan is None:
                continue
            physical(z, plan, "solver boards")
            physical(
                wk.Instance(H, W, b, a, n),
                [(y, x, h, w, m, nr) for x, y, w, h, nr, m in plan],
                "transposed boards",
            )
    print("physical", dict(stats))


if __name__ == "__main__":
    abstract()
    boards()
