"""Direct geometry and finite differential checks for the waste reduction."""

import unittest
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, pairwise, product
from math import gcd

import waste_kernel as wk
from waste_kernel import (
    Grid,
    Instance,
    certificate,
    change_sides,
    check_grids,
    deficit,
    reduce_pallet,
    verify,
)


def family(t):
    """A two-vacancy layout for arbitrary consecutive sides t,t+1, t>=2."""
    z = Instance(
        2 * t * t + t + 1, 2 * t * t + 3 * t + 2, t, t + 1, 4 * t * t + 4 * t + 5
    )
    b = t + 1
    s, q = t * t, t * (t - 1)
    out = []

    def pair(x, y, w, h, i, j):
        out.append(Grid(x, y, w, h, i, j))
        out.append(Grid(z.W - x - w * i, z.H - y - h * j, w, h, i, j))

    pair(0, 0, b, t, b, t)
    pair(0, s, t, b, t - 1, t + 2)
    pair(q, s + t, t, b, 1, 2)
    pair(q + t, s + t + b, t, b, 1, 1)
    for i in range(3):
        out.append(Grid(q + i * t, s + i * b, b, t, 1, 1))
    return z, tuple(sorted(out))


def naive(z):
    """Independent cell search, branching on the leftmost lowest free cell.

    Return a tile list, or None when search proves there is no placement.
    Every boundary and placement uses the original input lengths directly.
    """
    W, H, a, b, n = z
    if z.waste < 0:
        return None

    @cache
    def visit(sky, left):
        if left == 0:
            return ()
        y = min(sky)
        if W * H - sum(sky) < left * a * b or y + min(a, b) > H:
            return None
        x = sky.index(y)
        for w, h in dict.fromkeys(((a, b), (b, a))):
            if x + w <= W and y + h <= H and max(sky[x : x + w]) == y:
                child = sky[:x] + (y + h,) * w + sky[x + w :]
                result = visit(child, left - 1)
                if result is not None:
                    return (Grid(x, y, w, h, 1, 1),) + result
        if W * H - sum(sky) > left * a * b:
            return visit(sky[:x] + (y + 1,) + sky[x + 1 :], left)
        return None

    try:
        return visit((0,) * W, n)
    finally:
        visit.cache_clear()


def labels(end):
    return range(min(0, end), max(0, end) + 1)


def literal_change(sm):
    """Enumerate source and target retained coordinates independently."""
    z, t = sm.old, sm.new
    for axis in (0, 1):
        ai = sm.first[axis] if sm.first else None
        bj = sm.second[axis] if sm.second else None

        def endpoints(a, b, ai=ai, bj=bj):
            ia = (
                {u % a: u for u in labels(ai)}
                if ai is not None
                else dict(enumerate(range(a)))
            )
            jb = (
                {u % b: u for u in labels(bj)}
                if bj is not None
                else dict(enumerate(range(b)))
            )
            return [
                (w, ia[w % a], jb[w % b])
                for w in range(a * b + 1)
                if w % a in ia and w % b in jb
            ]

        old = endpoints(z.a, z.b)
        new = endpoints(t.a, t.b)
        if [p[1:] for p in old] != [p[1:] for p in new]:
            raise AssertionError((sm, axis, "labels", old, new))
        prior = 0
        for (x, _, _), (y, _, _) in zip(old, new):
            if sm.endpoint(x, axis) != y or sm.endpoint(y, axis, True) != x:
                raise AssertionError((sm, axis, "transport", x, y))
            if x - y < prior:
                raise AssertionError((sm, axis, "contraction", x, y))
            prior = x - y
        if sm.endpoint(z[axis], axis) != t[axis]:
            raise AssertionError((sm, axis, "wall"))
        for idx in (1, 2):
            last = {}
            for p, r in zip(old, new):
                u = p[idx]
                if u in last:
                    ox, ny = last[u]
                    s1, s2 = (z.a, t.a) if idx == 1 else (z.b, t.b)
                    if (r[0] - ny) // s2 > (p[0] - ox) // s1:
                        raise AssertionError((sm, axis, "multiplicity", idx, p, r))
                last[u] = p[0], r[0]


def arithmetic_instances(limit):
    """Every pair of signs and both divisors of each tested area."""
    for a in range(2, limit):
        for b in range(a + 1, limit + 1):
            if gcd(a, b) != 1:
                continue
            for k in range(1, min(a, 5) + 1):
                all_pairs = [
                    (d * s, (k // d) * s)
                    for d in range(1, k + 1)
                    if k % d == 0
                    for s in (-1, 1)
                ]
                for ax, by in product(all_pairs, repeat=2):
                    W, H = [
                        2 * a * b + (i + (j - i) * a * pow(a, -1, b)) % (a * b)
                        for i, j in zip(ax, by)
                    ]
                    z = Instance(W, H, a, b, (W * H - k) // (a * b))
                    if z.waste == k and max(deficit(z, a), deficit(z, b)) <= k:
                        yield z


def check_parallel(m):
    """Every pair of interleavings of two fixed lists, up to length m."""
    count = 0
    for n in range(1, m + 1):

        def words(s, n=n):
            for a in combinations(range(n), s):
                flags = set(a)
                c = [0, 0]
                word = []
                for i in range(n):
                    t = int(i in flags)
                    c[t] += 1
                    word.append((t, c[t]))
                yield tuple(word)

        for s in range(n + 1):
            for f, t in product(words(s), repeat=2):
                order = {v: i for i, v in enumerate(t)}
                work = list(f)
                for step in range(n):
                    pairs = [
                        i for i in range(n - 1) if order[work[i]] > order[work[i + 1]]
                    ]
                    if not pairs:
                        break
                    if any(r == l + 1 for l, r in pairwise(pairs)):
                        raise AssertionError((f, t, pairs))
                    for i in pairs:
                        work[i], work[i + 1] = work[i + 1], work[i]
                if tuple(work) != t:
                    raise AssertionError((f, t, work))
                count += 1
    return count


class KernelTests(unittest.TestCase):
    def test_opening_and_transport(self):
        core, witness = family(5)
        self.assertEqual(core, Instance(56, 67, 5, 6, 125))
        self.assertEqual(len(witness), 11)
        for t in (5, 6, 7, 8, 10, 100, 2**300 + 3, 2**1600):
            z, g = family(t)
            plan = reduce_pallet(*z)
            self.assertEqual(plan.core, core)
            self.assertEqual(plan.sides.transport(g), list(witness))
            self.assertEqual(plan.lift(witness), list(g))
            self.assertTrue(verify(*z, witness))
            self.assertTrue(check_grids(z, g))
            self.assertEqual(z.waste, 2)

    def test_giant_lift(self):
        z, _ = family(2**302 + 1)
        add = 2**1900 + 31
        _, base = family(5)
        for transpose in (False, True):
            W, H = z.W + add * z.a * z.b, z.H
            if transpose:
                W, H = H, W
            scale = 2**73
            original = Instance(
                W * scale + 1,
                H * scale + scale - 1,
                z.b * scale,
                z.a * scale,
                z.n + add * z.H,
            )
            r = reduce_pallet(*original)
            left = add - r.periods
            self.assertTrue(left > 0 and r.periods > 2**1800)
            grids = list(base) + [
                Grid(56, 0, 6, 5, 5 * left, 11),
                Grid(56, 55, 5, 6, 6 * left, 2),
            ]
            if transpose:
                grids = [Grid(y, x, h, w, j, i) for x, y, w, h, i, j in grids]
            self.assertTrue(verify(*original, grids))
            final = r.lift(grids)
            self.assertTrue(check_grids(original, final))
            self.assertLessEqual(len(final), len(grids) + 2)

    def test_integer_arithmetic(self):
        count = 0
        for m in range(2, 23):
            for v in range(1, m):
                if gcd(v, m) > 1:
                    continue
                for end in range(1 - m, m):
                    subset = sorted({j * v % m for j in labels(end)})
                    for x in range(m):
                        expected = max(u for u in subset if u <= x)
                        self.assertEqual(wk._predecessor(x, m, v, end), expected)
                        count += 1
        print("direct predecessor comparisons", count)

    def test_farey(self):
        count = 0
        for n in range(1, 23):
            terms = sorted(
                {Fraction(i, j) for j in range(1, n + 1) for i in range(j + 1)}
            )
            for a in range(n + 1, 55):
                for u in range(1, a):
                    if gcd(u, a) != 1:
                        continue
                    l, q, h, r = wk.farey_gap(u, a, n)
                    i = terms.index(Fraction(l, q))
                    self.assertEqual(terms[i + 1], Fraction(h, r))
                    self.assertTrue(l * a < u * q and u * r < h * a)
                    count += 1
        self.assertEqual(wk.farey_gap(1, 2**1901, 2**1700), (0, 1, 1, 2**1700))
        print("Farey intervals checked", count)

    def test_small_differential(self):
        reasons = Counter()
        for A in range(1, 9):
            for B in range(1, A + 1):
                for a in range(1, 7):
                    for b in range(a, 8):
                        for n in range(1, A * B // (a * b) + 2):
                            z = Instance(A, B, a, b, n)
                            expected = naive(z) is not None
                            plan = reduce_pallet(*z)
                            result = certificate(*z)
                            self.assertEqual(result is not None, expected, z)
                            if expected:
                                self.assertTrue(verify(*z, result))
                                if plan.sides:
                                    self.assertTrue(check_grids(z, plan.lift(result)))
                            reasons[plan.reason, expected] += 1
        print("small original input comparisons", sum(reasons.values()), dict(reasons))

    def test_order_and_multiplicity(self):
        counts = Counter()
        for z in arithmetic_instances(14):
            sm = change_sides(z)
            if z == sm.new:
                continue
            counts["both" if sm.first else "one"] += 1
            self.assertLessEqual(sm.new.a, z.a)
            self.assertLessEqual(sm.new.b, z.b)
            self.assertLessEqual(sm.new.n, z.n)
            self.assertEqual(sm.new.waste, z.waste)
            literal_change(sm)
        print("independently ordered periods", counts)

    def test_branch_and_validation(self):
        for values in (
            (2, 3, -1, 1, 1),
            (True, 3, 1, 2, 3),
            (1.0, 2, 3, 4, 5),
            (3, 3, 2, 2, 0),
        ):
            self.assertRaises(ValueError, reduce_pallet, *values)
        self.assertFalse(verify(1, 1, 1, 1, 2, ()))
        self.assertTrue(verify(2, 3, 1, 2, 3, ()))
        self.assertFalse(verify(2, 3, 1, 2, 3, [(0, 0, 1, 2, 3, 1)]))
        z, _ = family(100)
        base = list(family(5)[1])
        for bad in (
            False,
            None,
            [],
            base[:-1],
            base + [base[0]],
            [[True, 0, 5, 6, 1, 1]],
            [(-1, 0, 5, 6, 1, 1)],
            [(0, 0, 5, 6, 1)],
            [(0, 0, 5, 6, 1, 2**900)],
            [None],
            [[0, 0, 5, 6, 1, 1.0]],
        ):
            self.assertFalse(verify(*z, bad))
        with self.assertRaises(ValueError):
            reduce_pallet(*z).lift(base[:-1])
        p = 35
        x = 10**40 * p + 1
        r = reduce_pallet(x, x, 5, 7, (x * x - 1) // p)
        self.assertTrue(r.answer)
        self.assertEqual(r.reason, "uniform range")

    def test_geometric_scope(self):
        bars = reduce_pallet(5, 5, 1, 3, 8)
        self.assertTrue(bars.answer)
        self.assertEqual(bars.reason, "bars")
        with self.assertRaises(ValueError):
            bars.lift([Grid(0, 0, 1, 1, 1, 1)])
        z = Instance(2, 8, 2, 7, 1)
        sm = change_sides(z)
        self.assertEqual(sm.new, Instance(2, 6, 2, 5, 1))
        self.assertEqual(
            sm.transport([Grid(0, 0, 2, 7, 1, 1)]), [Grid(0, 0, 2, 5, 1, 1)]
        )
        self.assertEqual(
            sm.transport([Grid(0, 0, 2, 5, 1, 1)], reverse=True),
            [Grid(0, 0, 2, 7, 1, 1)],
        )

    def test_parallel_rounds(self):
        self.assertEqual(check_parallel(8), 17576)


if __name__ == "__main__":
    unittest.main(verbosity=2)
