"""Independent geometry and projection comparisons for projection_grids.py.

In the first two comparisons only, the reference implementations expand
small examples. The last test checks occupied supports across huge indices
arithmetically. Run with assertions enabled.
"""

from collections import Counter
from itertools import product
from math import gcd
from random import Random

from audit_projection_verifier import (
    candidates,
    expand,
    packings,
    physical,
    project,
    random_blocks,
)
from audit_turns import check
from projection_verifier import verify_projections

from projection_grids import realize


def compare(W, H, a, b, p, t, h, v, truth, stats, *, materialize):
    n = sum(c * d for _, c, _, d in h + v)
    if not n:
        return
    assert gcd(a, b) == 1
    raw = (7 * W + 2, 7 * H + 6, 7 * b, 7 * a, n, p, t, h, v)
    grids = realize(*raw)
    assert (grids is not None) == truth, raw
    stats["feasible" if truth else "infeasible"] += 1
    if not truth:
        return
    check(*raw[:5], grids[0] + grids[1])
    stats["grids"] += len(grids[0]) + len(grids[1])
    if materialize:
        tiles = []
        for direction, items in enumerate(grids):
            for g in items:
                for i, j in product(range(g.columns), range(g.rows)):
                    tiles.append((direction, g.x + i * g.w, g.y + j * g.h))
        assert len(tiles) == n
        slots = project(tiles, (range(p, W, b), range(t, H, b)), (b, b))
        assert slots == (tuple(sorted(expand(h, a))), tuple(sorted(expand(v, a))))
        stats["tiles"] += n


def exhaustive():
    stats = Counter()
    for W, H, a, b in (
        (2, 2, 1, 1),
        (3, 3, 1, 2),
        (2, 5, 2, 3),
        (4, 4, 2, 3),
        (5, 5, 2, 3),
        (5, 6, 2, 3),
        (6, 6, 2, 3),
    ):
        layouts = packings(W, H, a, b, b)
        for p, t in product(range(b), repeat=2):
            P, T = range(p, W, b), range(t, H, b)
            possible = {project(L, (P, T), (b, b)) for L in layouts}
            for (h, hb), (v, vb) in product(candidates(P, H, a), candidates(T, W, a)):
                compare(
                    W,
                    H,
                    a,
                    b,
                    p,
                    t,
                    hb,
                    vb,
                    (h, v) in possible,
                    stats,
                    materialize=True,
                )
    return stats


def small_random():
    rng = Random(551826)
    stats = Counter()
    for step in range(1000):
        a = rng.randint(1, 4)
        b = a + rng.randint(1, 5) if step < 850 else rng.randint(43, 110)
        while gcd(a, b) > 1:
            b += 1
        cap = 7 if step < 850 else 3
        W, H = rng.randint(b, cap * b), rng.randint(b, cap * b)
        p, t = rng.randrange(b), rng.randrange(b)
        h = random_blocks(rng, W, H, a, b, p)
        v = random_blocks(rng, H, W, a, b, t)
        truth = physical(W, H, a, b, b, p, t, h, v)
        compare(W, H, a, b, p, t, h, v, truth, stats, materialize=True)
    return stats


def long_and_tall():
    # Four blocks with long periods, omitted sample indices and both phases
    # of the last row. Compare with the separate period resizing verifier.
    stats = Counter()
    for a, e, slack, phase in product(
        (1, 2, 3, 5, 8, 13), (8, 16, 79, 521), (0, 1), range(5)
    ):
        b = (1 << e) * a + 1
        I = (1 << e) + 5
        J = 3 * I + 7
        p = (2 * a, 2 * a + 1, b - a - 1, b - a, b // 2)[phase]
        t = (3 * a + 1, 3 * a, b - a, b - a - 1, b // 2 + 1)[phase]
        W, H = p + I * b, t + J * b - slack
        h = ((0, I, t - a, 1), (0, 1, t + b, ((J - 1) * b - slack) // a))
        v = ((0, 1, 0, W // a), (1, J - 1, p - a, 1))
        truth = slack == 0 or p % a == 0
        assert verify_projections(W, H, a, b, 1, p, t, h, v) == truth
        compare(W, H, a, b, p, t, h, v, truth, stats, materialize=False)
    return stats


if __name__ == "__main__":
    for fn in (exhaustive, small_random, long_and_tall):
        print(fn.__name__, dict(fn()), flush=True)
