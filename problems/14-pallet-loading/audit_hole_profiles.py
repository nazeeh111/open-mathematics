"""Check residue labels, corner profiles, geometric sweeps and block moves.

Run python3 -B audit_hole_profiles.py in the pallet-loading project for
the complete audit. Use --synthetic-only for the standalone checks.
The project examples import four.py and its existing local dependencies.
"""

import argparse
import random
from itertools import pairwise

rng = random.Random(55)


def walk(start, lengths, axis=0):
    result = [tuple(start)]
    for d in lengths:
        x = list(result[-1])
        x[axis] += d
        result.append(tuple(x))
        axis ^= 1
    return result


def delta(points):
    return [(i, q[i] - p[i]) for p, q in pairwise(points) for i in (0, 1) if q[i] != p[i]]


def reduce_path(points, m):
    out = []
    for axis, n in delta(points):
        if n % m == 0:
            continue
        if out and out[-1][0] == axis:
            n += out.pop()[1]
        if n % m:
            out.append((axis, n % m))
    return tuple(out)


def crossings(points, y):
    return [u[0] for u, v in pairwise(points) if min(u[1], v[1]) <= y < max(u[1], v[1])]


def inside(edges):
    assert len(edges) % 2 == 0
    return list(zip(edges[::2], edges[1::2]))


def disjoint_union(pairs):
    result = []
    for x0, x1 in sorted(pairs):
        assert x0 <= x1
        if x0 == x1:
            continue
        if result:
            assert result[-1][1] <= x0, (pairs, x0)
            if result[-1][1] == x0:
                result[-1] = result[-1][0], x1
                continue
        result.append((x0, x1))
    return result


def partition(P0, Q0, P, Q, rects):
    levels = sorted(
        {y for p in (P0, Q0, P, Q) for x, y in p} | {y for r in rects for y in (r[1], r[3])}
    )
    for z in levels[:-1]:
        old = inside(sorted(crossings(P0, z) + crossings(Q0, z)))
        new = inside(sorted(crossings(P, z) + crossings(Q, z)))
        strips = [(x0, x1) for x0, y0, x1, y1 in rects if y0 <= z < y1]
        assert disjoint_union(old) == disjoint_union(new + strips), (z, old, new, strips)


def can_fill(n, a, b):
    return n >= 0 and (n * pow(a, -1, b) % b) * a <= n


def tileable(r, a, b):
    x, y, s, t = r
    w, h = s - x, t - y
    p = a * b
    return (
        w > 0
        and h > 0
        and any(
            (
                w % a == 0 and h % b == 0,
                w % b == 0 and h % a == 0,
                w % p == 0 and can_fill(h, a, b),
                h % p == 0 and can_fill(w, a, b),
            )
        )
    )


def shifts(a, b, points, first_north, last_east, lead=None, tail=None):
    # Both boundaries have been put in the orientation of P by transposition.
    p = a * b
    xs = [x for x, y in points[1::2]]
    ys = [y for x, y in points[1::2]]
    x0, y1 = points[0][0], points[-1][1]
    assert len(xs) == len(ys)
    rects = []

    def east(i):
        return (xs[i - 1] if i else x0), xs[i]

    def north(i):
        return ys[i], (ys[i + 1] if i + 1 < len(ys) else y1)

    if lead is not None:
        k, x = lead
        amount = (x - xs[0]) // p * p
        assert amount > 0
        for i in range(k):
            lo, hi = north(i)
            assert hi < lo
            rects.append((xs[i], hi, xs[i] + amount, lo))
            xs[i] += amount
    if tail is not None:
        k, y = tail
        amount = (ys[-1] - y) // p * p
        assert amount > 0
        for i in range(len(ys) - k, len(ys)):
            lo, hi = east(i)
            assert hi < lo
            rects.append((hi, ys[i] - amount, lo, ys[i]))
            ys[i] -= amount
    for i in range(1, last_east + 1):
        target = ys[i - 1] + 2 * p
        if ys[i] < target:
            lo, hi = east(i)
            z = target + (ys[i] - target) % p
            rects.append((lo, ys[i], hi, z))
            ys[i] = z
    for i in range(len(xs) - 2, first_north - 1, -1):
        target = xs[i + 1] - 2 * p
        if xs[i] > target:
            lo, hi = north(i)
            z = target - (target - xs[i]) % p
            rects.append((z, lo, xs[i], hi))
            xs[i] = z
    assert all(tileable(r, a, b) for r in rects)
    lengths = [
        d
        for i in range(len(xs))
        for d in (east(i)[1] - east(i)[0], north(i)[1] - north(i)[0])
    ]
    assert all(d > 0 and can_fill(d, a, b) for d in lengths)
    out = walk(points[0], lengths)
    for m in (a, b):
        assert reduce_path(out, m) == reduce_path(points, m)
    assert out[-1] == points[-1]
    return out, rects


def disk(W, H, a, b, coherent, straight=0):
    p = a * b

    def fill():
        return (
            rng.choice((p, a, b)) * rng.randint(1, 6)
            if not coherent
            else p * rng.randint(1, 6)
        )

    def corner():
        return [d for _ in range(rng.randint(1, 8)) for d in (fill(), -fill())]

    def width(v):
        return sum(v[::2])

    def height(v):
        return -sum(v[1::2])

    def interface(left, right, marker, mask):
        if straight & mask:
            return [right - left]
        z = [marker - left]
        acc = 0
        for _ in range(rng.randint(1, 8)):
            d = rng.randint(-p, p) or 1
            d *= p if coherent else 1
            if coherent:
                d = max(-3 * p, min(3 * p, d))
            acc += d
            z.extend([d, p * rng.randint(1, 4) if coherent else rng.randint(2 * p, 5 * p)])
        if acc == 0:
            acc = p
            z[-2] += acc
        z.extend([-acc, right - left - sum(z[::2])])
        assert all(r >= p for r in z[::2])
        return z

    sw, se, ne, nw = (corner() for _ in range(4))
    # Opposite sides use strictly staggered interface positions.
    rb, rt = W // 3 * 2, W // 3
    sl, sr = H // 3 * 2, H // 3
    if coherent:
        rb, rt, sl, sr = [x // p * p for x in (rb, rt, sl, sr)]
    bottom = interface(width(sw), W - width(se), rb, 1)
    right = interface(height(se), H - height(ne), sr, 2)
    left = interface(height(sw), H - height(nw), sl, 4)
    top = interface(width(nw), W - width(ne), rt, 8)
    first = sw + bottom
    second = [abs(d) for d in se[::-1]]
    P0 = walk((0, height(sw)), first + second + right + [-d for d in ne])
    Q0 = walk((height(sw), 0), left + [abs(d) for d in nw] + top)
    assert P0[-1] == Q0[-1][::-1]
    P, R = shifts(
        a,
        b,
        P0,
        len(first) // 2,
        (len(first) + len(second)) // 2,
        (len(sw) // 2, (rb + rt) // 2),
        (len(ne) // 2, (sl + sr) // 2),
    )
    Q, S = shifts(a, b, Q0, len(left) // 2, (len(left) + len(nw)) // 2)
    Q0 = [u[::-1] for u in Q0]
    Q = [u[::-1] for u in Q]
    R += [(v, u, z, w) for u, v, w, z in S]
    partition(P0, Q0, P, Q, R)
    if coherent:
        for m in a, b:
            assert reduce_path(P, m) == reduce_path(Q, m)
    D, E = P[-1][0] - P[0][0], P[-1][1] - P[0][1]
    X, Y = P[1][0] - P[0][0], P[-1][1] - P[-2][1]
    V, U = Q[1][1] - Q[0][1], Q[-1][0] - Q[-2][0]
    assert min(X + U - D, Y + V - E) >= 1000 * (max(len(P), len(Q)) + 5) * p
    return len(R)


def token(a, b):
    p = a * b
    for r, s in ((a, b), (b, a)):
        u = 2 * p + r * rng.randrange(s)
        block = [2 * p + s * rng.randrange(r) for _ in range(2 * rng.randint(1, 8) - 1)]
        before = walk((0, 0), [3 * p] + block + [u])
        after = walk((0, 0), [u] + block + [3 * p])
        rectangles = [
            (x - (3 * p - u), y, x, Y) for (x, y), (X, Y) in pairwise(before) if Y > y
        ]
        assert all(tileable(z, a, b) for z in rectangles)
        partition(before, after, [(0, 0)], [(0, 0)], rectangles)
        for m in a, b:
            assert reduce_path(before, m) == reduce_path(after, m)


def original(A, B, a, b, n):
    from four import packing_bounds, verify_plan

    upper, plan = packing_bounds(A, B, a, b)
    assert upper == n and verify_plan(A, B, a, b, n, plan)
    # Every retained grid boundary contracts in the two residue graphs.
    for box in plan:
        w, h = box.w * box.columns, box.h * box.rows
        ring = walk((box.x, box.y), [w, h, -w, -h])
        assert all(not reduce_path(ring, m) for m in (a, b))
    print("original", A, B, a, b, n, "grids", len(plan))


def corner(a, b, flush):
    """Pair incident end lists and compare a split before and after extension.

    The two cut lines meet at the origin. The upper right corner of the
    incident tile can be flush with either cut. A reach is measured from
    the cut, and a band contains an integral number of tiles transversely.
    """
    p = a * b
    w, h = rng.choice(((a, b), (b, a)))
    x = 0 if flush & 1 else rng.randrange(w)
    y = 0 if flush & 2 else rng.randrange(h)

    def profile(start, size):
        before, after = [start], [start]
        v = start[1]
        for i in range(1, size + 1):
            s, t = rng.choice(((a, b), (b, a)))
            u = rng.randrange(s)
            d = rng.randint(1, 5) * t
            for points, reach in ((before, u), (after, u + 4 * p * i)):
                points.extend([(reach, v), (reach, v - d)])
            v -= d
        return before, after

    old_h, new_h = profile((x, y - h), rng.randint(3, 10))
    old_v, new_v = profile((y, x - w), rng.randint(3, 10))

    def join(horizontal, vertical):
        return [t[::-1] for t in reversed(vertical)] + [(x, y)] + horizontal

    old = join(old_h, old_v)
    new = join(new_h, new_v)
    for axis, length in delta(new):
        assert (length > 0) == (axis == 0)
        assert can_fill(abs(length), a, b)
    for m in (a, b):
        assert reduce_path(new, m) == reduce_path(old, m)

    # An adjacent band on the other side of the same transverse split.
    end = old_h[-1][1]
    far = rng.randrange(rng.choice((a, b)))
    farther = far + 4 * p * rng.randint(3, 10)
    old_edge = (max(far, old_h[-1][0]), end)
    new_edge = (max(farther, new_h[-1][0]), end)
    adjacent = [(far, end - a), (far, end)]
    extended = [(farther, end - a), (farther, end)]
    for m in (a, b):
        for u, v in ((old_h, new_h), (adjacent, extended)):
            assert reduce_path(u + [old_edge, new_edge], m) == reduce_path(v + [new_edge], m)
    return (far > old_h[-1][0]) != (farther > new_h[-1][0])


def diagram(scale):
    """The two arcs in the disk figure, with long intervals multiplied by scale."""
    a, b = 2, 3
    p = a * b
    n = 66 * scale
    rb, rt, sl, sr = (k * scale for k in (43, 23, 42, 24))
    mid = 33 * scale
    lower = [
        (0, 6),
        (3, 6),
        (3, 3),
        (6, 3),
        (6, 0),
        (rb - 1, 0),
        (rb - 1, 3),
        (rb + 2, 3),
        (rb + 2, -1),
        (n - 6, -1),
        (n - 6, 2),
        (n - 3, 2),
        (n - 3, 5),
        (n, 5),
        (n, sr - 1),
        (n - 3, sr - 1),
        (n - 3, sr + 2),
        (n + 1, sr + 2),
        (n + 1, n - 6),
        (n - 2, n - 6),
        (n - 2, n - 3),
        (n - 5, n - 3),
        (n - 5, n),
    ]
    upper = [
        (0, 6),
        (0, sl - 1),
        (3, sl - 1),
        (3, sl + 2),
        (-1, sl + 2),
        (-1, n - 6),
        (2, n - 6),
        (2, n - 3),
        (5, n - 3),
        (5, n + 1),
        (rt - 1, n + 1),
        (rt - 1, n - 2),
        (rt + 2, n - 2),
        (rt + 2, n),
        (n - 5, n),
    ]
    P0, Q0 = ([(x * p, y * p) for x, y in path] for path in (lower, upper))
    P, r = shifts(a, b, P0, 4, 6, (2, mid * p), (2, mid * p))
    qt, s = shifts(a, b, [t[::-1] for t in Q0], 2, 4)
    Q = [t[::-1] for t in qt]
    strips = r + [(y, x, v, u) for x, y, u, v in s]
    partition(P0, Q0, P, Q, strips)
    assert all(reduce_path(P, m) == reduce_path(Q, m) for m in (a, b))
    expected_p = [
        (0, 6),
        (mid, 6),
        (mid, 8),
        (mid + 3, 8),
        (mid + 3, 10),
        (rb - 1, 10),
        (rb - 1, 12),
        (rb + 2, 12),
        (rb + 2, 14),
        (n - 17, 14),
        (n - 17, 16),
        (n - 15, 16),
        (n - 15, 18),
        (n - 13, 18),
        (n - 13, sr - 1),
        (n - 11, sr - 1),
        (n - 11, sr + 2),
        (n - 9, sr + 2),
        (n - 9, mid - 3),
        (n - 7, mid - 3),
        (n - 7, mid),
        (n - 5, mid),
        (n - 5, n),
    ]
    expected_q = [
        (0, 6),
        (0, sl - 1),
        (3, sl - 1),
        (3, sl + 2),
        (5, sl + 2),
        (5, n - 8),
        (7, n - 8),
        (7, n - 6),
        (9, n - 6),
        (9, n - 4),
        (rt - 1, n - 4),
        (rt - 1, n - 2),
        (rt + 2, n - 2),
        (rt + 2, n),
        (n - 5, n),
    ]
    assert P == [(x * p, y * p) for x, y in expected_p]
    assert Q == [(x * p, y * p) for x, y in expected_q]
    if scale > 1:
        runs = len(P0) + len(Q0) - 2
        assert min(rb - rt, sl - sr) >= 10**6 * runs
    return len(strips)


def exercise(synthetic_only=False):
    if not __debug__:
        raise RuntimeError("run the profile audit with assertions enabled")
    rng.seed(55)
    if not synthetic_only:
        for case in ((43, 26, 3, 7, 53), (81, 27, 5, 7, 62), (37, 30, 3, 8, 45)):
            original(*case)
    total = count = swaps = 0
    for A, B, a, b in (
        (43, 26, 3, 7),
        (81, 27, 5, 7),
        (37, 30, 3, 8),
        (992, 1760, 21, 32),
        (874, 1012, 13, 46),
        (10, 9, 2**127 - 1, 2**127),
    ):
        for _ in range(16):
            W, H = A * a * b * 10**7, B * a * b * 10**7
            for clean in False, True:
                total += disk(W, H, a, b, clean)
                count += 1
            token(a, b)
            swaps += 2
    print("synthetic cells", count, "swept rectangles", total, "block swaps", swaps)
    straight_total = changes = 0
    for a, b in ((1, 3), (2, 3), (13, 46), (2**127 - 1, 2**127)):
        for mask in range(16):
            for clean in False, True:
                straight_total += disk(a * b * 10**10, a * b * 10**10, a, b, clean, mask)
            for flush in range(4):
                changes += corner(a, b, flush)
    print("straight/jumping cells", 128, "swept rectangles", straight_total)
    print("paired corner profiles", 256, "changes of farther band", changes)
    print("disk figure at 2 scales, swept rectangles", diagram(1) + diagram(10**9))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--synthetic-only",
        action="store_true",
        help="omit the three examples requiring the project",
    )
    exercise(parser.parse_args().synthetic_only)
