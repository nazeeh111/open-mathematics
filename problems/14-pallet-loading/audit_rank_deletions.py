"""Audit the near-bound construction by direct expansion and area."""

from collections import Counter
from math import gcd
from random import Random

from waste_kernel import Instance, check_grids

from audit_crossing_ranks import need, objects, original
from crossing_ranks import Plan, lower_plan, optimum, parameters


def verify(X, T, stats, full=False):
    G = [T.grid_at(i) for i in range(T.slots)]
    G = tuple(g for g in G if g)
    Y = X._replace(n=T.count)
    need(check_grids(Y, G), Y, T, G)
    stats["layouts"] += 1
    stats["grids"] += len(G)
    stats["removed"] += T.removed
    stats["max removed"] = max(stats["max removed"], T.removed)
    stats["max diagonal"] = max(stats["max diagonal"], min(T.shortened, T.board.m))
    stats["positive" if T.board.s == 1 else "negative"] += 1
    if T.shortened:
        for i in range(1, T.board.beta + 1):
            for j in range(1, T.board.m + 1):
                x, g = T._row(i, j)
                z = T.board
                y, h = T._col(i, j)
                clean = i > T.shortened or T._short_column(i) != j
                pg = T._row(i, j - 1)[1]
                need(clean == (g >= pg))
                if not clean:
                    h = (i - 1) // z.m
                    need(0 <= T._omitted(h) < z.n)
                    v = Plan(z, T.scale, T.transposed, T.runs, T.shortened, T.decrease)
                    if z.s > 0:
                        ri, cj = T._wave(h)
                        cut = T._strip(ri - 1, cj, True)
                        point = (
                            cut.x + cut.w * (cut.cols - 1),
                            cut.y + cut.h * (cut.rows - 1),
                            cut.w,
                            cut.h,
                        )
                    else:
                        ri, cj = T._wave(h)
                        cut = T._strip(ri, cj, False)
                        point = (cut.x + cut.w * (cut.cols - 1), cut.y, cut.w, cut.h)
                    t = z.m - j + 1
                    _, a, b = v.crossing(i, j)
                    base = (i - 1) * z.b + (t - 1) * z.band
                    xmin, xmax = sorted((a, b))
                    ymin, ymax = sorted((base + z.b, base + z.band))
                    p, q, w, h = point
                    need(
                        p <= xmin < xmax <= p + w and q <= ymin < ymax <= q + h,
                        T,
                        i,
                        j,
                        point,
                    )
                    stats["negative contacts"] += 1
    if full:
        explicit = {
            (x + i * w, y + j * h, w, h)
            for x, y, w, h, c, r in G
            for i in range(c)
            for j in range(r)
        }
        indexed = {tuple(T.tile_at(i)[:4]) for i in range(T.count)}
        need(explicit == indexed and len(explicit) == T.count, Y, T, explicit ^ indexed)
        stats["indexed tiles"] += Y.n
    else:
        for i in sorted({0, T.count // 2, T.count - 1}):
            x, y, w, h, c, r = T.tile_at(i)
            need((c, r) == (1, 1))
            need(
                sum(
                    1
                    for a, b, u, v, C, R in G
                    if (u, v) == (w, h)
                    and a <= x < a + C * w
                    and b <= y < b + R * h
                    and (x - a) % w == (y - b) % h == 0
                )
                == 1
            )
            stats["sampled tiles"] += 1


def checks():
    stats = Counter()
    for X in objects(16, 30):
        z = parameters(*X)
        T = lower_plan(z)
        if T and T.removed and not T.runs:
            verify(X, T, stats, T.count < 80)
    print("small", dict(stats), flush=True)
    rng = Random(9092)
    stats = Counter()
    for _ in range(25000):
        a = rng.randint(12, 750)
        m = rng.randint(1, min(a - 1, 18))
        ell = rng.randint(1, (a - 1) // m)
        beta = rng.randint(1, min(55, a - m))
        if gcd(ell, a) > 1:
            continue
        s = rng.choice([1, -1])
        b = 2 * a - s * ell
        e = gcd(beta, m)
        k = beta // e
        l = m // e
        d = rng.randint(1, a // (k + l))
        X = original(a, b, k, l, d, e, s)
        if X is None:
            continue
        z = parameters(*X)
        if z is None:
            continue
        T = lower_plan(z)
        if T and T.removed and not T.runs:
            verify(X, T, stats, T.count < 100 and stats["layouts"] < 100)
            if stats["layouts"] >= 1100:
                break
    print("larger", dict(stats), flush=True)


def middle():
    stats = Counter()
    rng = Random(711)
    for _ in range(35000):
        a = rng.randint(15, 500)
        m = rng.choice([3, 5, 7, 9])
        ell = rng.randint(1, (a - 1) // m)
        if gcd(a, ell) > 1:
            continue
        s = rng.choice([1, -1])
        b = 2 * a - s * ell
        d = rng.randint(1, (a - 1) // (m + 2))
        X = original(a, b, 2, m, d, 1, s)
        if X is None:
            continue
        z = parameters(*X)
        if not z:
            continue
        T = lower_plan(z)
        if T and T.runs and T.removed:
            need(T.count == X.n - 1)
            verify(X, T, stats, T.count < 500 and stats["layouts"] <= 30)
            if stats["layouts"] >= 200:
                break
    need(stats["positive"] and stats["negative"])
    print("middle column", dict(stats), flush=True)


def pairs():
    stats = Counter()
    for r in (2, 3, 4, 6, 14, 20, 21, 22):
        n = 96 * r * r + 44 * r + 5
        for a in (15 * r + 1, 15 * r + 6):
            b = 2 * a - 5
            X = Instance(
                (12 * r + 3) * b + 30 * r - a, (4 * r + 1) * b + 10 * r + 5, a, b, n
            )
            T = optimum(*X[:4])
            need(T and T.count == n - (a % 15 == 6))
            verify(X, T, stats, r <= 6)
    print("pairs", dict(stats), flush=True)
    for r in (2**20, 2**400 + 1, 2**2048 + 1):
        for a in (15 * r + 1, 15 * r + 6):
            b = 2 * a - 5
            W, H = (12 * r + 3) * b + 30 * r - a, (4 * r + 1) * b + 10 * r + 5
            n = 96 * r * r + 44 * r + 5
            plan = optimum(W, H, a, b)
            need(plan and plan.count == n - (a % 15 == 6))
            for i in (0, plan.count // 2, plan.count - 1):
                g = plan.tile_at(i)
                need(g.x >= 0 and g.x + g.w <= W and g.y >= 0 and g.y + g.h <= H)
            print(
                "parameter bits",
                r.bit_length(),
                "count bits",
                n.bit_length(),
                "removed",
                plan.removed,
                flush=True,
            )


if __name__ == "__main__":
    middle()
    pairs()
    checks()
