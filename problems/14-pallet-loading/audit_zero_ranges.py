"""Checks for wider ranges of stacks, the growing quotient and shared walls."""

from collections import Counter
from random import Random

from audit_zero_width import endpoints, lines, sweep
from zero_width import Family, bounds, decide, lookup, range_e, verify


def possible(s, q, e):
    c, r = divmod(q, s + 1)
    if s < 5 or c < 1 or c > s - 2 or r < 2 or not c <= e <= s - 2:
        return False
    if c > 1:
        return e == c
    if e > q - s - 2:
        return False
    return all(
        1 + s * (e - j) < (q - e) * ((s - 2 - j) // (q - s - 1) + 1) for j in (0, 1)
    )


def check_sample(s, q, e, stats):
    t = q - e
    assert s + 2 <= t < q
    omega = 1 + s * e
    b = (q + 1) * s + 1
    assert omega * b < (s * s + 1) * b
    for v in range(e + 1):
        r = (s - 2 - v) // (q - s - 1) + 1
        assert 1 + s * (e - v) < t * r
        stats["deficiency inequalities"] += 1
    assert (s - 1) * (s + q) >= (t - 2) * (s + 1)
    assert (t - 2) * (s + 1) <= s * (q - 1)
    k, r = divmod(q, s + 1)
    d = (s * t + s + q - k - 2) // (s + q - k - 1)
    u = ((s + 1) * t + s + q - 1) // (s + q)
    assert 0 <= u - d <= 1 and u <= s
    stats["parameters with k>3" if k > 1 else "parameters with k=3"] += 1


def candidates(s, q, stats):
    limits = range_e(s, q)
    literal = [e for e in range(1, s + 1) if possible(s, q, e)]
    assert literal == ([] if limits is None else list(range(limits[0], limits[1] + 1)))
    for e in literal:
        check_sample(s, q, e, stats)
    if not literal:
        return
    lo, hi = limits
    special = {lo, hi, (lo + hi) // 2}
    for e in special:
        F = Family(s, q, e)
        P = F.full
        W, H, a, b, N = P.base, P.height, P.a, P.b, P.count
        for u, n in (
            (F.left, N - 2),
            (W, N - 2),
            (W + 1, N - 1),
            (W + F.onset, N),
            (W + s, N),
        ):
            data = (u, H, a, b)
            assert bounds(*data) == (n, n), (F, u, n, bounds(*data))
            ans = decide(*data, n)
            assert ans and ans[0] and verify(*data, n, ans[1])
            assert decide(*data, n + 1) == (False, None)
            stats["endpoint pairs"] += 1
        if e > lo:
            # Between two windows the lower descriptor is still attainable.
            assert decide(W + s + 1, H, a, b, N)[0]
            assert decide(W + s + 1, H, a, b, N + q * q + s * (q + 1) - 1) == (
                False,
                None,
            )
            stats["adjacent windows"] += 1


def long_family(j, stats):
    s = j * j + 1
    q = s + j + 1
    assert range_e(s, q) == (1, j - 1)
    for e in (1, max(1, j // 2), j - 1):
        F = Family(s, q, e)
        P = F.full
        assert F.onset == P.necessary
        for W, n in (
            (F.left, P.count - 2),
            (P.base + 1, P.count - 1),
            (P.base + F.onset, P.count),
        ):
            raw = W, P.height, P.a, P.b, n
            ok, code = decide(*raw)
            assert ok and verify(*raw, code)
            idx = n // 2
            x, y, w, h = lookup(*raw, code, idx)
            assert (
                0 <= x < x + w <= W
                and 0 <= y < y + h <= P.height
                and {w, h} == {P.a, P.b}
            )
            stats["many-window addresses"] += 1
            stats["window bits"] = max(stats["window bits"], (j - 1).bit_length())


def malformed():
    F = Family(10, 15, 3)
    P = F.full
    raw = P.base, P.height, P.a, P.b, P.count - 2
    assert decide(*raw) == (True, "1")
    for code in (0, True, "01", "", None, b"1", "2"):
        assert not verify(*raw, code)
    for i in (-1, P.count - 2, 0.0, False):
        try:
            lookup(*raw, "1", i)
        except IndexError:
            continue
        raise AssertionError("invalid address accepted")


def main():
    rng = Random(31337)
    stats = Counter()
    malformed()
    for s in range(5, 35):
        for q in range(s + 1, 2 * s + 2):
            candidates(s, q, stats)
        for c in {2, 3, s - 2, s - 1}:
            for r in {0, 1, 2, s // 2, s}:
                candidates(s, c * (s + 1) + r, stats)
    print("parameters", dict(stats), flush=True)
    for s, q, e in ((5, 8, 1), (5, 14, 2), (10, 15, 3), (6, 23, 3)):
        F = Family(s, q, e)
        P = F.full
        lines(F, stats)
        endpoints(F, rng, stats)
        for w, n in (
            (F.left, P.count - 2),
            (P.base + 1, P.count - 1),
            (P.base + F.onset, P.count),
        ):
            sweep(F, w, n, stats)
        print("through", s, q, e, dict(stats), flush=True)
    for j in (3, 16, 97, 2**47 + 5, 2**127 + 3):
        long_family(j, stats)
    s = 2**123 + 13
    for c, r in ((s - 2, s), (s - 3, 2), (s // 2, s // 4)):
        F = Family(s, c * (s + 1) + r, c)
        endpoints(F, rng, stats)
    print("totals", dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    main()
