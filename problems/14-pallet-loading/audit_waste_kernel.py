"""Replay the kernel against the original five-input packing model.

Uses the established project grid verifier and full-profile optimizer. The
small signed cases also use an independent region search on the original
input and at the output of the normalization and side changes.
"""

from collections import Counter
from itertools import product
from math import gcd

import cyclic
from frontier import _transitions, frontier_maximum

from test_waste_kernel import family, naive
from waste_kernel import (
    Instance,
    certificate,
    decode,
    deficit,
    encode,
    reduce_pallet,
    solve_core,
    verify,
    verify_word,
    width_threshold,
)


def project_check(z, grids):
    g = gcd(z.a, z.b)
    lifted = [
        cyclic.Grid(x // g, y // g, w // g, h // g, c, r) for x, y, w, h, c, r in grids
    ]
    assert cyclic.verify_grids(*z, lifted)


def examples():
    base, proof = family(5)
    raw = encode(*base, proof)
    assert len(raw) == 127 and raw.count(b".") == 2
    print("core", tuple(base), "word", raw)
    for t in (5, 7, 100, 2**300 + 19, 2**2200):
        z, g = family(t)
        project_check(z, g)
        plan = reduce_pallet(*z)
        assert plan.core == base and verify(*z, proof)
        assert plan.sides.transport(g) == list(proof)
        transformed = plan.lift(proof)
        assert list(g) == transformed
        project_check(z, transformed)
        project_check(z, plan.lift(decode(*z, raw)))
        print(
            "verified binary family at",
            t.bit_length(),
            "bits per short side",
            "with",
            z.n.bit_length(),
            "count bits",
        )
        p = t * (t + 1)
        z = Instance(p + 1, p + 1, t, t + 1, p + 2)
        neg = reduce_pallet(*z)
        assert neg.core == Instance(13, 13, 3, 4, 14)
        assert naive(neg.core) is None and certificate(*z) is None
        assert not verify(*z, proof)
    print("verified all 5 negative contractions to", tuple(neg.core))
    for i in range(len(raw)):
        mutated = raw[:i] + b"X" + raw[i + 1 :]
        assert not verify_word(*base, mutated)
    for bad in (False, None, b"", raw[1:], raw + b"a", b"a" * 127, b"." * 127):
        assert not verify_word(*base, bad)
    print("malformed words rejected", len(raw) + 7)


def forced_small():
    counts = Counter()
    seen = set()
    for a in range(2, 12):
        for b in range(a + 1, 16):
            if gcd(a, b) > 1:
                continue
            for k in range(1, 5):
                pairs = [
                    (d * s, (k // d) * s)
                    for d in range(1, k + 1)
                    if k % d == 0
                    for s in (-1, 1)
                ]
                for left, right in product(pairs, repeat=2):
                    X, Y = [
                        (i + (j - i) * a * pow(a, -1, b)) % (a * b)
                        for i, j in zip(left, right)
                    ]
                    for s, t in ((0, 0), (1, 0), (0, 1), (1, 1)):
                        W, H = X + s * a * b, Y + t * a * b
                        n = (W * H - k) // (a * b)
                        z = Instance(W, H, a, b, n)
                        if (
                            z in seen
                            or min(W, H) < b
                            or n < 1
                            or n > 14
                            or max(deficit(z, a), deficit(z, b)) > k
                        ):
                            continue
                        seen.add(z)
                        plan = reduce_pallet(*z)
                        if not plan.sides or plan.core == z:
                            continue
                        direct, core = naive(z), naive(plan.core)
                        assert (direct is None) == (core is None), (z, plan.core)
                        key = (
                            "joint" if plan.sides.first else "single",
                            "yes" if core else "no",
                        )
                        counts[key] += 1
                        if core:
                            checked = plan.lift(core)
                            project_check(z, checked)
                            reduced = plan.sides.transport(direct)
                            project_check(plan.core, reduced)
                            word = encode(*z, core)
                            assert verify_word(*z, word)
                            project_check(z, plan.lift(decode(*z, word)))
    print("small independent contractions", sum(counts.values()), dict(counts))


def native_values(H, a, b, limit):
    """Compute all widths in one pass through the established transitions."""
    empty = (0,) * H
    graph = {}
    layer = {empty: 0}
    values = [0]
    for _ in range(limit):
        new = {}
        for key, score in layer.items():
            if key not in graph:
                graph[key] = tuple(_transitions(key, ((a, b), (b, a))).items())
            for nxt, add in graph[key]:
                value = score + add
                if value > new.get(nxt, -1):
                    new[nxt] = value
        layer = new
        values.append(layer[empty])
    return values


def periods():
    counts = Counter()
    for a, b in ((2, 3), (2, 5), (3, 4), (3, 5)):
        for H in range(b, 7):
            p = a * b
            vals = native_values(H, a, b, width_threshold(H, a, b, 6) + 2 * p)
            if H <= 4 or a >= 3:
                assert vals[-1] == frontier_maximum(len(vals) - 1, H, a, b)
                counts["reference matrix powering"] += 1
            for k in range(1, 7):
                threshold = width_threshold(H, a, b, k)
                start = threshold - p
                for W in range(start, threshold + 2 * p):
                    n, rem = divmod(W * H - k, p)
                    if rem:
                        continue
                    z = Instance(W, H, a, b, n)
                    result = vals[W]
                    previous = vals[W - p]
                    if W >= threshold and wk_fills(H, a, b):
                        assert (result >= n) == (previous >= n - H)
                        counts["period at threshold"] += 1
                    for instance in (z, Instance(H, W, b, a, n)):
                        plan = reduce_pallet(*instance)
                        if plan.answer is None:
                            assert min(plan.core.W, plan.core.H) == H
                            assert (plan.core.a, plan.core.b) == (a, b)
                            ans = vals[max(plan.core.W, plan.core.H)] >= plan.core.n
                        else:
                            ans = plan.answer
                        assert (result >= n) == ans, (instance, plan.core, result)
                        counts[plan.reason, ans] += 1
    # Height p+1 permits only a boundary vacancy when a,b>2, while
    # all full columns admit a filling sum. Height p-1 has the other sign.
    for H in (11, 13):
        a, b = 3, 4
        limit = width_threshold(H, a, b, 1)
        values = native_values(H, a, b, limit + 48)
        for W in range(limit, limit + 48):
            n, rem = divmod(W * H - 1, 12)
            if rem:
                continue
            z = Instance(W, H, a, b, n)
            plan = reduce_pallet(*z)
            assert plan.periods and plan.answer is None
            assert not (values[W] >= n)
            assert not (values[plan.core.W] >= plan.core.n)
            assert solve_core(plan.core) is None
            counts["negative across threshold"] += 1
    print("native frontier comparisons", dict(counts))


def wk_fills(H, a, b):
    return any((H - i * a) % b == 0 for i in range(H // a + 1))


if __name__ == "__main__":
    examples()
    forced_small()
    periods()
