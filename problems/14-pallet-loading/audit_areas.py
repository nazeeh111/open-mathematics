"""Geometric tests against the project modules, with no downloaded dependencies."""
from collections import Counter
from dataclasses import replace
from fractions import Fraction
from math import gcd, isqrt
from random import Random
from types import SimpleNamespace
from unittest import TestCase, main

from cyclic import Grid, bar_bound, footprint
from inverse_areas import (C, PANEL, Layout, area_budget, check_dag, classify, decide,
                           forced_counts, inverse_data, make_dag, one_row_sufficient, packets,
                           prefix_bound, slopes, three_areas, three_check,
                           uniform, walk, waste)
from panel_replay import check_partition
from paired import _List
from replay_areas import AreaPlan, overlaps, verify_plan
from weights import slopes as project_slopes


def partition(owner, removed):
    """Check all rectangular identities by corners independently of order."""
    counts = Counter()

    def add(p, coefficient):
        for x, sx in ((p.left, 1), (p.left + p.w, -1)):
            for y, sy in ((p.bottom, 1), (p.bottom + p.h, -1)):
                counts[p.parent, x, y] += coefficient * sx * sy

    for original in owner.original:
        add(original, 1)
    for p in removed:
        add(p, -1)
    return all(v == 0 for v in counts.values())


def lower_instance(k):
    a, b = 2 * k * k, 2 * k**3 + 1
    p = a * b
    m = isqrt(k) // 4

    def crt(x, y):
        return m * p + y + b * ((x - y) % a)
    W, H = crt(k * k, k**3), crt(k, 1)
    return W, H, a, b, (W * H - k**3) // p


def _prefix_scan(W, H, a, b, sig, tau, cells, vacancies):
    """Literal forward scan of all cells, independent of the formula for N."""
    r, s, u, v = sig * W % a, sig * H % a, tau * W % b, tau * H % b
    starts = Counter(x for x, y, w, h in cells if w == b)
    empty = Counter(x for x, y in vacancies)
    M = [0] * a
    D = [0] * a
    P = [0] * b
    # At integer x, read both the left and right wall if present. A cut at W
    # can contribute before its class vanishes, so continue one more period.
    for x in range(W + b):
        P[x % b] += empty[x]
        diff = P[(x - 1) % b] - P[x % b]
        if x % b == 0:
            diff += tau * v
        if x >= W and (x - W) % b == 0:
            diff -= tau * v
        assert -v <= diff <= v and (a * starts[x] - diff) % b == 0
        M[x % a] += starts[x]
        D[x % a] += diff
    start = 0 if sig == 1 else -r
    f = (r * pow(b, -1, a)) % a
    E = {(start + j * b) % a for j in range(f)}
    for z in range(a):
        assert a * D[z] == tau * v * ((W - tau * u) // b) + (s - sig * tau * v) * (f - a * int(z in E))
        assert a * M[z] == sum(M) + ((sig * H - s) // a) * (a * int(z in E) - f)
    assert sum(M) >= prefix_bound(W, H, a, b, sig, tau)


def _stack_family(m, i, eps, exceptions):
    """Arithmetic regression at the three adjacent forced column positions."""
    a, b = m * m - 4, 2 * (m * m - 4) + 1
    p = a * b
    W = 2 * p - 2 * m * a + 2 * b
    x = (b - 2 * i) * a + eps * b
    assert x + b - 1 == (b - 2 * (i - 1)) * a + eps * b
    assert x - b + 1 == (b - 2 * (i + 1)) * a + eps * b
    assert W - x - 1 == (b - 2 * (m - 1 - i)) * a + (1 - eps) * b
    c = m - exceptions
    assert a * (2 * b - 2 * (m - c)) + c > W


class Audit(TestCase):
    def test_long_transposed_plan(self):
        # With the short wall first both source rectangles have width 2q
        # and height 1. The q columns match directly, two cells at a time.
        reads = 0
        for bits in (127, 1023):
            q = 1 << bits
            a, b = 4, 4*q + 1
            T = PANEL*a*b
            W, H = 2*q*T + 1, T + 2*q
            self.assertEqual(area_budget(W, H, a, b), 20*q - 10)
            self.assertEqual(area_budget(H, W, a, b), 2*q)
            for X, Y in ((W, H), (H, W)):
                n = W*H // (a*b)
                self.assertIs(decide(X, Y, a, b, n), True)
                self.assertIs(decide(X, Y, a, b, n+1), False)
                plan = AreaPlan(X, Y, a, b)
                self.assertTrue(plan.transpose)
                self.assertEqual((plan.count, plan.k, plan.panels), (q, 2*q, (1, q+1)))
                for i in (0, 1, q // 3, q // 2, q - 2, q - 1):
                    step = plan.step(i)
                    self.assertEqual((step.c, step.d), (1, 2))
                    self.assertEqual(step.before, plan.step(i-1).after if i else plan.first)
                    self.assertEqual(step.after, plan.step(i+1).before if i+1 < q else plan.last)
                    self.assertTrue(step.valid(a, b, plan.state_limit, plan.conjugator_limit))
                    reads += 1
        print("long transposed indexed reads", reads, "up to 2^1023 steps", flush=True)

    def test_wall_orders(self):
        # The shorter side is the reading width. Recomputing the dissection
        # after transposition would exceed the area available for the panels.
        T = 20 * PANEL
        total, reads = [0, 0, 0], 0
        for W, H, budgets, count, panels in [
                (2*T + 1, T + 2, (10, 2), 1, (1, 1)),
                (15*T + 1, T + 12, (24, 15), 13, (1, 13)),
                (16*T + 6, T + 2, (25, 16), 15, (1, 15)),
                (8*T + 6, 2*T + 2, (25, 16), 15, (2, 5)),
                (4*T + 6, 4*T + 2, (25, 16), 15, (4, 1))]:
            n = W*H // 20
            self.assertEqual((area_budget(W, H, 4, 5), area_budget(H, W, 4, 5)), budgets)
            self.assertTrue(budgets[1]*T*T <= W*H < budgets[0]*T*T)
            for X, Y in ((W, H), (H, W)):
                self.assertEqual(classify(X, Y, 4, 5, n), (True, "matching vacancy areas"))
                self.assertIs(decide(3*X + 1, 3*Y + 2, 15, 12, n), True)
                self.assertIs(decide(X, Y, 4, 5, n + 1), False)
                plan = AreaPlan(X, Y, 4, 5, compress=X > Y)
                self.assertEqual((plan.W, plan.H, plan.count), (W, H, count))
                self.assertEqual(plan.panels, panels)
                self.assertTrue(plan.transpose)
                self.assertEqual((plan.step(0).c, plan.step(0).d), (1, 2))
                before = plan.first
                for j in range(count):
                    move = plan.step(j)
                    self.assertEqual(move.before, before)
                    for step in (move, plan.step(j, turned=True)):
                        self.assertTrue(step.valid(4, 5, plan.state_limit, plan.conjugator_limit))
                    before = move.after
                    reads += 1
                self.assertEqual(before, plan.last)
                if count > 1:
                    patch = plan.step(plan.full.count).local
                    self.assertTrue(patch.flip)
                    self.assertEqual(patch.residues, (13, 14))
                total = [a+b for a, b in zip(total, verify_plan(plan))]
        print("wall-order tests, reads, exterior grids, interfaces, DAG nodes", reads, total,
              flush=True)

    def test_swept_rectangles(self):
        """Independently fill both margins in each branch of the one-row proof."""
        branches, larger, specific = [0, 0], 0, False
        for a in range(2, 15):
            for b in range(2, 15):
                if gcd(a, b) != 1:
                    continue
                p = a * b
                for r in range(1, min(a, b)):
                    f = r * pow(b, -1, a) % a
                    D, M = b * (a - f), a * pow(a, -1, b)
                    N, Q = D + r, M - 1
                    flip = max(D, M) > max(p - D, p - M)
                    cost = min(max(D, M), max(p - D, p - M))
                    length = max(1, p // (2 * cost))
                    for s in range(1, min(a, 1 + (b - 1) // r)):
                        k = r * s
                        # The first sufficient width with these positive residues.
                        W0 = k + b * ((r - k) * pow(b, -1, a) % a)
                        H0 = 1 + b * ((s - 1) * pow(b, -1, a) % a)
                        H = PANEL * p + H0
                        levels = 1 + 4 * s * Fraction(cost, p)
                        W = ((PANEL * p) ** 2 * levels - H * W0) / (H * p)
                        W = -(-W.numerator // W.denominator) * p + W0
                        self.assertTrue(one_row_sufficient(W, H, a, b, k))
                        self.assertLessEqual((s + length - 1) // length, levels)
                        for j in sorted({min(s, length), s % length} - {0}):
                            z = (Layout(j, 1, p - D, p - N, p - Q, p - M, b, a) if flip
                                 else Layout(1, j, N, D, M, Q, a, b))
                            X, Y = z.size
                            self.assertTrue(z.valid())
                            self.assertEqual(z.loss, r * j)
                            self.assertLess(max(X, Y), 2 * p)
                            sign = 1 if flip else -1
                            self.assertEqual((X % a, Y % a), (sign*r % a, sign*j % a))
                            self.assertEqual((X % b, Y % b), (-sign*r*j % b, -sign % b))
                            width, height = 2 * p + X % p, 2 * p + Y % p
                            grids, holes = [], []

                            def grid(x, y, w, h, side):
                                if w and h:
                                    other = p // side
                                    self.assertEqual((w % side, h % other), (0, 0))
                                    grids.append(Grid(x, y, side, other, w // side, h // other))

                            for item in walk(make_dag(z)):
                                if item.tag == -1:
                                    holes.append((item.x, item.y, item.w, item.h))
                                else:
                                    grid(item.x, item.y, item.w, item.h,
                                         z.neg if item.tag == -2 else z.pos)
                            # The right margin abuts two lengths R*M and T*Q.
                            # The top margin spans the whole width.
                            y = z.R * z.M
                            grid(X, 0, width - X, y, z.pos)
                            grid(X, y, width - X, Y - y, z.neg)
                            x = a * (width * pow(a, -1, b) % b)
                            grid(0, Y, x, height - Y, a)
                            grid(x, Y, width - x, height - Y, b)
                            out = SimpleNamespace(W=width, H=height, a=a, b=b, k=r*j)
                            count = check_partition(out, grids, holes)
                            self.assertEqual(count * p + r*j, width * height)
                            branches[flip] += 1
                            larger += max(X, Y) >= p
                            if (a, b, r, s, j) == (3, 5, 2, 1, 1):
                                self.assertEqual((X, Y, width, height, count), (8, 19, 38, 34, 86))
                                specific = True
        self.assertTrue(specific and min(branches) and larger)
        print("swept rectangles in both branches", branches, "large local boxes", larger,
              "38 by 34 checked", flush=True)

    def test_costs(self):
        pairs = 0
        for m in range(2, 60):
            for c in range(1, m):
                if gcd(c, m) != 1:
                    continue
                inv = pow(c, -1, m)
                best = [Fraction(m), Fraction(m)]
                for h in range(1, m):
                    for j, sign in enumerate((1, -1)):
                        best[j] = min(best[j], Fraction((sign * h * inv) % m, h))
                    self.assertEqual(slopes(m, c, h), tuple(best))
                    self.assertEqual(project_slopes(m, c, h)[0], tuple(best))
                    pairs += 1
        print("slope checks", pairs, flush=True)

    def test_rectangles(self):
        rng = Random(81283)
        cases = pieces = peak = depth = 0
        for k in range(1, 151):
            factors = [(a, k // a) for a in range(1, k + 1) if k % a == 0]

            def draw():
                if rng.randrange(3):
                    return [rng.choice(factors)]
                j = rng.randrange(k)
                return [(1, j), (k - j, 1)]
            for D in (1, 2, 4, 8, 16, 64, 256):
                left, right = draw(), draw()
                A, B = _List(left, ()), _List(right, ())
                pairs = []
                sets = 0
                for bundle in overlaps(A, B, D):
                    sets += 1
                    for i, j in bundle:
                        self.assertEqual(i.w * i.h, j.w * j.h)
                        self.assertLessEqual(max(i.w, i.h, j.w, j.h), D)
                        A.pop(i)
                        B.pop(j)
                        pairs.append((i, j))
                self.assertLessEqual(sets, sum(packets(x, y, D) for x, y in left + right) - 1)
                self.assertTrue(partition(A, [u for u, _ in pairs]))
                self.assertTrue(partition(B, [v for _, v in pairs]))
                self.assertFalse(A.items or B.items)
                peak = max(peak, A.maximum, B.maximum)
                depth = max(depth, A.depth, B.depth)
                cases += 1
                pieces += len(pairs)
        print("dissections", cases, "pairs", pieces, "pending", peak, "prefix", depth, flush=True)

    def test_projection(self):
        rng = Random(2782)
        n = pairs = max_state = max_prefix = 0
        for a, b in [(2, 3), (4, 5), (5, 7), (6, 11), (7, 8), (7, 13), (8, 17),
                     (9, 23), (10, 19), (10, 21), (11, 12), (15, 31), (23, 47), (29, 30)]:
            p = a * b
            for _ in range(10):
                H = rng.randrange(3 * p, 4 * p)
                W = rng.randrange(4 * p, 5 * p)
                k = footprint(W, H, a, b)
                self.assertEqual(waste(W, H, a, b), k)
                if not k:
                    continue
                plan = AreaPlan(W, H, a, b)
                steps = tuple(plan.all_groups())
                self.assertEqual(len(steps), plan.count)
                self.assertEqual(steps[0][0].before, plan.first)
                for source, col in zip(plan.sources, (0, 1)):
                    self.assertTrue(partition(_List(*source), [pair[col] for _, pair in steps if pair]))
                self.assertLessEqual(plan.count, area_budget(W, H, a, b))
                for i, (t, pair) in enumerate(steps):
                    for step in (t, t.reflect(), t.reflect(transpose=True),
                                 t.reflect(transpose=True).reflect()):
                        self.assertTrue(step.valid(a, b, plan.state_limit, plan.conjugator_limit))
                        max_state = max(max_state, len(step.before), len(step.after))
                        max_prefix = max(max_prefix, len(step.g))
                    if hasattr(t, "local"):
                        z = t.local.layout
                        self.assertTrue(check_dag(*z.size, z.neg, z.pos, z.loss, make_dag(z)))
                        self.assertEqual(z.loss, pair[0].w * pair[0].h)
                    else:
                        self.assertEqual(t.c * t.d, pair[0].w * pair[0].h if pair else 0)
                    self.assertEqual(t.after, steps[i + 1][0].before if i + 1 < plan.count else plan.last)
                n += 1
                pairs += plan.count
        print("word plans", n, "moves", pairs, "state", max_state, "conjugator", max_prefix, flush=True)

    def test_prefix(self):
        count = valid = 0
        # Every exact packing with two positive tight products on these boards.
        for a, b, max_size in [(2, 3, 10), (3, 4, 12), (3, 5, 12),
                               (4, 5, 13), (4, 7, 14), (5, 6, 15)]:
            p = a * b
            for W in range(b, max_size + 1):
                for H in range(b, W + 1):
                    k = W * H % p
                    if not k or k != bar_bound(W, H, a) or k != bar_bound(W, H, b):
                        continue
                    signs = forced_counts(W, H, a, b, k)
                    full = (1 << (W * H)) - 1
                    rectangles = []
                    for h, w in ((a, b), (b, a)):
                        bitmask = sum(((1 << w) - 1) << (W * j) for j in range(h))
                        rectangles.append((w, h, bitmask))

                    def rec(mask, tiles, holes):
                        nonlocal count, valid
                        if mask == full:
                            count += 1
                            for sig, tau in signs:
                                def inside(x, edge, m, sign):
                                    return (x % m < edge % m) == (sign == 1)
                                if not all(inside(x, W, m, e) and inside(y, H, m, e)
                                           for x, y in holes for m, e in ((a, sig), (b, tau))):
                                    continue
                                _prefix_scan(W, H, a, b, sig, tau, tiles, holes)
                                _prefix_scan(W, H, b, a, tau, sig, tiles, holes)
                                _prefix_scan(H, W, a, b, sig, tau,
                                             [(y, x, h, w) for x, y, w, h in tiles],
                                             [(y, x) for x, y in holes])
                                _prefix_scan(H, W, b, a, tau, sig,
                                             [(y, x, h, w) for x, y, w, h in tiles],
                                             [(y, x) for x, y in holes])
                                valid += 1
                                break
                            return
                        z = ((~mask & full) & -(~mask & full)).bit_length() - 1
                        x, y = z % W, z // W
                        for w, h, r in rectangles:
                            r <<= z
                            if x + w <= W and y + h <= H and not r & mask:
                                rec(mask | r, tiles + [(x, y, w, h)], holes)
                        if len(holes) < k:
                            rec(mask | 1 << z, tiles, holes + [(x, y)])
                    rec(0, [], [])
        self.assertEqual(count, valid)
        self.assertGreater(valid, 0)
        print("literal product packings", count, "axis/order scans", 4 * count, flush=True)

    def test_lower(self):
        for k in (*range(64, 513), 2**160, 2**512 + 3):
            A, B, a, b, n = lower_instance(k)
            p = a * b
            self.assertEqual(A * B - n * p, k**3)
            self.assertEqual(inverse_data(a, b)[2], k)
            self.assertLess(A * B * 4, k * p**2)
            self.assertGreater(prefix_bound(A, B, a, b, 1, 1) * 3, k * p)
            self.assertIs(decide(A, B, a, b, n), False)
            big = isqrt(2 * k) + 2
            W, H = A % p + C * big * p, B % p + C * big * p
            self.assertTrue(uniform(W, H, a, b))
            self.assertIs(decide(W, H, a, b, W * H // p), True)
        print("two-scale families", 451, flush=True)

    def test_coverage(self):
        rng = Random(63070)
        n = 0
        for _ in range(8000):
            a = rng.getrandbits(32) + 2
            b = a + rng.getrandbits(34) + 1
            if gcd(a, b) > 1:
                continue
            n += 1
            p = a * b
            W, H = rng.randrange(2 * p, 6 * p), rng.randrange(2 * p, 6 * p)
            k = footprint(W, H, a, b)
            neg, pos, J, D = inverse_data(a, b)
            self.assertLessEqual(2 * D, a)
            self.assertLessEqual(2 * D * pow(neg, -1, pos), pos)
            self.assertLess(b, (4 * J + 2) * D)
            self.assertLessEqual(area_budget(W, H, a, b), 350 * b // D + 120 * a.bit_length())
        print("uniform scale checks", n, flush=True)

    def test_dag(self):
        n = 0
        old, new = 1, 1
        for _ in range(140):
            for R, T in [(new, old), (old, new), (1 << _, 1), ((1 << _) + old, old)]:
                z = Layout(R, T, 6, 5, 6, 5, 3, 5)
                dag = make_dag(z)
                self.assertTrue(check_dag(*z.size, z.neg, z.pos, z.loss, dag))
                self.assertLess(len(dag), 12 * (R + T).bit_length())
                self.assertFalse(check_dag(*z.size, z.neg, z.pos, z.loss + 1, dag))
                self.assertFalse(check_dag(*z.size, z.neg, z.pos, z.loss, dag[:-1]))
                n += 1
            old, new = new, old + new
        print("recursive arrays and mutations", n, flush=True)

    def test_three(self):
        n = grids = gaps = 0
        for m in (*range(7, 108), 2**40, 2**500 + 1):
            for J, L in ((2, 2), (5, 2), (2, 20), (5, 15)):
                data = three_areas(m, J, L)
                a, b, W, H, N, outer, children = data
                self.assertTrue(three_check(*data))
                self.assertFalse(three_check(a, b, W, H, N + 1, outer, children))
                damaged = (replace(outer[0], x=1),) + outer[1:]
                self.assertFalse(three_check(a, b, W, H, N, damaged, children))
                for g in (1, 3):
                    self.assertIs(decide(g * W + g - 1, g * H, g * b, g * a, N), True)
                    self.assertIs(decide(g * H, g * W, g * a, g * b, N + 1), False)
                if m < 200:
                    boxes = []
                    holes = []
                    for x0, y0, leaf, neg in [(0, 0, outer, a)] + [
                            (x, y, walk(make_dag(z)), z.neg) for x, y, z in children]:
                        for item in leaf:
                            x, y, w, h = x0 + item.x, y0 + item.y, item.w, item.h
                            if item.tag == -1:
                                holes.append((x, y, w, h))
                                continue
                            u = neg if item.tag == -2 else a * b // neg
                            v = a * b // u
                            self.assertEqual((w % u, h % v), (0, 0))
                            boxes.append(Grid(x, y, u, v, w // u, h // v))
                    out = SimpleNamespace(a=a, b=b, W=W, H=H, k=m * m)
                    self.assertEqual(check_partition(out, boxes, holes), N)
                    grids += len(boxes)
                    gaps += len(holes)
                    n += 1
            for i in (2, m // 2, m - 3):
                for e in (0, 1):
                    _stack_family(m, i, e, 2)
            p = a * b
            v = W - (J - 1) * p
            self.assertIs(decide(v, v, a, b, v * v // p), False)
        print("three-piece sweeps", n, "grids", grids, "gaps", gaps,
              "large-only checks", 8, flush=True)

    def test_index(self):
        scans = 0
        for j in (24, 45, 80, 151):
            k = 2**j
            for a, b in ((k + 1, k + 3), (k * k + 1 - k, k * k + 1)):
                t = a // 2
                p = a * b

                def crt(x, y):
                    return x + a * ((y - x) * pow(a, -1, b) % b)

                plan = AreaPlan(k * C * p + p + crt(1, t), k * C * p + crt(t, 1), a, b)
                self.assertEqual(plan.k, t)
                self.assertGreater(plan.count, k // 4)
                for i in (0, 1, plan.count // 3, plan.count // 2, plan.count - 2, plan.count - 1):
                    move = plan.step(i)
                    self.assertTrue(move.valid(a, b, plan.state_limit, plan.conjugator_limit))
                    self.assertEqual(move.before, plan.step(i - 1).after if i else plan.first)
                    self.assertEqual(move.after, plan.step(i + 1).before if i + 1 < plan.count else plan.last)
                    scans += 1
        print("indexed transitions and neighboring states", scans, flush=True)

    def test_panels(self):
        totals = [0, 0, 0]
        for a, b, m in ((7, 9, 2), (5, 6, 1), (2**120 + 13, 2**121 + 27, 2**47)):
            p = a * b

            def crt(x, y):
                return x + a * ((y - x) * pow(a, -1, b) % b)

            for compress in ((True,) if m > 2 else (False, True)):
                W, H = 32 * PANEL * p + crt(1, m), PANEL * p + crt(m, 1)
                plan = AreaPlan(W, H, a, b, compress=compress)
                self.assertEqual(plan.k, m)
                if m > 2:
                    self.assertTrue(plan.step(0).local.layout.R + plan.step(0).local.layout.T > 2**40)
                totals = [x + y for x, y in zip(totals, verify_plan(plan))]
        print("five panel sweeps, outside grids, holes or interfaces, DAG nodes", totals, flush=True)


if __name__ == "__main__":
    main(verbosity=2)
