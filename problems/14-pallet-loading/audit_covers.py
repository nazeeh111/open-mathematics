"""Replay the short-cover article with explicit coordinates on small inputs."""

from collections import Counter
from fractions import Fraction
from math import gcd
from random import Random

from cover_bounds import (
    Plan,
    blocks,
    decide,
    encode,
    exact,
    parameters,
    ratio,
    read,
    split,
    thresholds,
    verify,
)


def example(f, s, t, sign=1, step=None, q=None, residual=1):
    """A one-step price family. step is b-a."""
    if q is None:
        q = s + int(sign <= 0)
    if step is None:
        step = t * residual
    p = q + 1
    a = q * step + sign * residual
    return Plan(f, s, t, p, q, a, a + step)


def raw(plan):
    w, h = plan.upper, plan.height
    if plan.transpose:
        w, h = h, w
    return w, h, plan.a, plan.b, plan.count


def inspect(plan, counters, per_packet=False):
    """Check original board, lane geometry and the number of tiles exactly."""
    assert verify(*raw(plan), plan)
    assert read(*raw(plan), encode(*raw(plan), plan)) == plan
    if plan.minimum is not None:
        assert decide(*raw(plan)).fits
    f, s, t, p, q, a, b = plan[:7]
    count = f * q + s * p
    before = []
    for lane in range(t):
        line = []
        bottom = 0
        j = 0
        short = 0
        while j < count:
            base = lane * count + j
            x, y, w, h = plan.tile(base)
            if plan.transpose:
                x, y, w, h = y, x, h, w
            assert y == bottom and (w, h) in ((a, b), (b, a))
            short += h == a
            k = q if h == a else p
            assert 0 <= x and x + k * w <= plan.upper
            line.append((y, y + h, x, x + k * w))
            for col in range(1, k) if per_packet else [k - 1]:
                v = plan.tile(base + col)
                assert v == (
                    (y, x + col * w, h, w) if plan.transpose else (x + col * w, y, w, h)
                )
                counters["tile queries"] += 1
            bottom += h
            j += k
            counters["packets"] += 1
        assert (
            j == count and short == f and len(line) == f + s and bottom == plan.height
        )
        i = j = 0
        while i < len(before) and j < len(line):
            y, top, _, right = before[i]
            lo, hi, left, _ = line[j]
            assert max(y, lo) < min(top, hi) and right <= left, (
                plan,
                lane,
                before[i],
                line[j],
            )
            counters["neighbor pairs"] += 1
            i += top <= hi
            j += hi <= top
        before = line
    counters["tiles represented"] += plan.count
    counters["boards"] += 1


def nearby(P, counts):
    assert P.minimum == P.upper
    W, H, a, b, n = raw(P)
    assert P in thresholds(W, H, a, b, n)
    for k in (1, 7):
        for u, v in ((k * a, k * b), (k * b, k * a)):
            for extra in (-1, 0):
                args = (k * (W + extra) + k - 1, k * H + k - 1, u, v, n)
                for i, j in (args[:2], args[1::-1]):
                    data = (i, j, u, v, n)
                    res = decide(*data)
                    assert res is not None and res.fits == (extra == 0), (P, data, res)
                    if res.fits:
                        assert verify(*data, res.witness)
                    counts["scaled or swapped decisions"] += 1


def arithmetic(counts):
    for f in range(2, 33):
        for s in range(f, 4 * f + 1):
            k, e = parameters(f, s)
            g, d = ratio(f, s)
            assert 0 <= g < d and f * g <= e * d and gcd(g, d) == 1
            assert exact(f, s) == (f * g == e * d)
            eligible = [
                Fraction(i, j)
                for j in range(1, f + 1)
                for i in range(e * j // f + 1)
                if j * j + i * i - k * i * j <= gcd(i, j) ** 2
            ]
            assert Fraction(g, d) == max(eligible)
            counts["admissible ratios"] += 1
            for x in (1, f // 2, f, f * f + 1, 37 * f + 3):
                y = x * g // d
                parts = list(split(f, e, x, y))
                assert len(parts) <= 2
                assert sum(n * u for n, u, v in parts) == x
                assert sum(n * v for n, u, v in parts) == y
                for n, u, v in parts:
                    assert n > 0 and 1 <= u <= f and 0 <= v < u and gcd(u, v) == 1
                    assert f * v <= e * u and u * u + v * v - k * u * v <= 1
                    if v:
                        c = (-pow(v, -1, u)) % u
                        p = (v * c + 1) // u
                        assert f * p - e * c > 0
                counts["splits"] += 1


def small(counts):
    # The first and last request on each side of a claimed threshold.
    for f, s, t in (
        (1, 4, 8),
        (2, 7, 5),
        (3, 5, 11),
        (5, 9, 17),
        (8, 11, 21),
        (7, 10, 17),
        (11, 16, 8),
        (18, 29, 77),
        (21, 32, 55),
    ):
        for sign in (-1, 0, 1):
            P = example(f, s, t, sign)
            assert P.lower <= P.upper
            if P.minimum is not None:
                nearby(P, counts)
            inspect(P, counts)
            counts["packet sign " + str(sign)] += 1
    for f, s, t in ((2, 3, 4), (4, 7, 10), (9, 11, 16), (5, 10, 11)):
        P = example(f, s, t)
        inspect(P._replace(transpose=True), counts, True)
    cases = []
    for f in range(3, 18):
        for s in range(f, 4 * f):
            k, e = parameters(f, s)
            if e == 0:
                continue
            for t in range(2, 40):
                P = example(f, s, t)
                for _, u, v in blocks(f, s, t):
                    if v and v * f < e * u and P.block_cost <= P.cycle_cost:
                        cases.append((P, k, e, u, v))
    R = Random(7355)
    for P, k, e, u, v in R.sample(cases, 14):
        counts["strict stretch"] += 1
        inspect(P, counts)
    print("small physical audit", dict(counts), flush=True)


def large(counts):
    from sys import modules

    m = 2**1024
    f = 3 * m
    s = 2 * (f - 1) - m
    t = 8 * m
    huge = example(f, s, t)
    before = set(modules)
    W, H, a, b, n = raw(huge)
    assert verify(*raw(huge), huge)
    assert read(*raw(huge), encode(*raw(huge), huge)) == huge
    assert decide(W - 1, H, a, b, n).fits is False and decide(W, H, a, b, n).fits
    assert "track_stretch" not in set(modules) - before
    print(
        "binary count bits",
        n.bit_length(),
        "certificate bits",
        len(encode(*raw(huge), huge)),
        "verification by integers only",
    )
    for j in (0, n // 3, n // 2, n - 1):
        x, y, w, h = huge.tile(j)
        assert 0 <= x and x + w <= W and 0 <= y and y + h <= H and {w, h} == {a, b}
        counts["large tile queries"] += 1
    for u in (12, 28, 53):
        r = 2**u
        # Three nontrivial coefficient sizes on a single stretched block.
        f = 5 * r + 2
        e = 2 * r + 1
        s = 3 * (f - 1) - e
        P = example(f, s, 18)
        assert P.minimum == P.upper
        for j in (0, P.count // 3, P.count - 1):
            x, y, w, h = P.tile(j)
            assert (
                0 <= x
                and x + w <= P.upper
                and 0 <= y
                and y + h <= P.height
                and {w, h} == {P.a, P.b}
            )
            counts["large tile queries"] += 1
    print("large cases", dict(counts), flush=True)


if __name__ == "__main__":
    counts = Counter()
    large(counts)
    small(counts)
    arithmetic(counts)
    print("total", dict(counts))
