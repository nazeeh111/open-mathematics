"""Compare the endpoint reachability formula with explicit slot graphs."""

from bisect import bisect_right
from collections import Counter
from random import Random

from audit_projections import solve


def slots(runs, a):
    return [x for l, r in runs for x in range(l, r, a)]


def exhaustive(rows, j, x, k, a):
    cur = {x}
    for i in range(j + 1, k + 1):
        cur = {q for q in slots(rows[i], a) if any(abs(p - q) < a for p in cur)}
    return cur


def compact(rows, a, j, x, k, counts):
    bs = [i for i, runs in enumerate(rows) if i == 0 or runs != rows[i - 1]]
    cuts = [rows[h] for h in bs]
    m = len(bs)
    j, k = bisect_right(bs, j) - 1, bisect_right(bs, k) - 1
    if j == k:
        counts["same"] += 1
        return {x}
    dist = a * (m + 1)
    if any(
        abs(endpoint - x) <= dist for runs in cuts for run in runs for endpoint in run
    ):
        counts["near"] += 1
        cur = {x}
        for h in range(j + 1, k + 1):
            cur = {
                q
                for q in slots(cuts[h], a)
                if abs(q - x) < dist and any(abs(q - p) < a for p in cur)
            }
        return cur
    lo, hi = x, x
    for h in range(j + 1, k + 1):
        nextlist = [(l, r) for l, r in cuts[h] if l < x < r]
        if not nextlist:
            counts["far blocked"] += 1
            return set()
        origin, _ = nextlist[0]
        lo -= (lo - origin) % a
        hi += (origin - hi) % a
    counts["far open"] += 1
    return set(range(lo, hi + 1, a))


def test():
    if not __debug__:
        raise RuntimeError("Run this audit without Python optimization")
    # Four layers from the reachability figure, with all endpoints far away.
    layers = [[(d, d + 60)] for d in (0, 1, 2, 0)]
    goals = ({30}, {28, 31}, {26, 29, 32}, {24, 27, 30, 33})
    for k, goal in enumerate(goals):
        assert (
            compact(layers, 3, 0, 30, k, Counter())
            == exhaustive(layers, 0, 30, k, 3)
            == goal
        )
    print("Reachable layers in the diagram", len(goals))
    rnd = Random(119524)
    counts = Counter()
    for trial in range(250):
        a = rnd.randint(1, 7)
        W = rnd.randint(60, 160) * a
        rows = []
        for z in range(rnd.randint(2, 8)):
            runs = []
            p = rnd.randrange(a)
            while p < W - a:
                q = min(p + a * rnd.randint(1, 90), p + (W - p) // a * a)
                runs.append((p, q))
                p = q + rnd.randrange(4 * a + 1)
            rows.extend([runs] * rnd.randint(1, 8))
        for _ in range(20):
            j = rnd.randrange(len(rows))
            k = rnd.randrange(j, len(rows))
            x = rnd.choice(slots(rows[j], a))
            goal = exhaustive(rows, j, x, k, a)
            got = compact(rows, a, j, x, k, counts)
            assert goal == got, (trial, j, k, x, a, rows, goal, got)
    gap = [[(0, 180)], [], [(0, 180)]]
    assert compact(gap, 3, 0, 90, 2, counts) == exhaustive(gap, 0, 90, 2, 3) == set()
    print("Reachability comparisons", dict(counts))
    for n in range(1, 13):
        for offset in (0, -1):
            ins = (
                6 * n,
                6 * n + 2,
                2,
                3,
                3,
                0,
                0,
                [(0, n, 6 * n + offset, 1)],
                [(0, 2 * n, 0, n)],
            )
            assert solve(*ins) == solve(*ins, trim=True) == (offset == 0)
    print("Two-block separation", 24)
    for a in range(2, 8):
        for n in range(2, 45):
            b = (n + 1) * a + 1
            W, H = 2 * b + (n - 1) * a, b + (n + 1) * a
            for k in range(n):
                p = b + k * a
                assert 0 <= p <= W - a
                low, hi = 1, min(b, H - b)
                for i in range(n):
                    u = (n - i) * a
                    if p < (i + 1) * a + b and p + a > (i + 1) * a:
                        low = max(low, u)
                    if p < b + i * a + b and p + a > b + i * a:
                        hi = min(hi, u)
                assert low == hi == (n - k) * a
    print("Forced-coordinate examples", 6 * 43)


if __name__ == "__main__":
    test()
