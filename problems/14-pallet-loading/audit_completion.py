"""Finite one-projection checks using explicit small domains.

Compare retiming and signed sums to direct physical placement search.
Run python3 -B audit_completion.py. No fixed-dimensional counter is required.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random


def overlap(x, w, u, d):
    return max(x, u) < min(x + w, u + d)


def test(W, H, a, b, t0, horiz, vert, counts):
    # Horizontal tiles are given as (x,y) lower-left pairs.
    # Vertical tiles have only (x,initial-track) pairs.
    keys = {(x, j) for x, j in vert}
    assert len(keys) == len(vert)
    tracks = range(-1, (H + b - 1) // b)
    pref = {j: [] for j in tracks}

    def union(it):
        out = []
        for l, r in sorted(it):
            if out and l <= out[-1][1]:
                out[-1] = (out[-1][0], max(r, out[-1][1]))
            else:
                out.append((l, r))
        return out

    moved = set()
    starts = {}
    for u in range(b + 1):
        current = {
            j: [(x, x + b) for x, y in horiz if y <= t0 + u + j * b < y + a]
            for j in tracks
        }
        for j in tracks:
            pref[j] = union(pref[j] + current[j])
            assert len(pref[j]) <= W // b

        @lru_cache(None)
        def forced(p, j, u=u):
            if (
                u == b
                or t0 + u + j * b >= H
                or any(overlap(l, r - l, p, a) for l, r in pref[j])
            ):
                return 1
            for r, k in keys:
                if k == j + 1 and overlap(r, a, p, a) and forced(r, k):
                    counts["cascade"] += 1
                    return 1
            return 0

        now = {(p, j) for p, j in keys if forced(p, j)}
        if u == 0 and now:
            return None
        assert moved <= now
        for p, j in now - moved:
            starts[p, j] = t0 + (j - 1) * b + u
        moved = now
        for p, j in moved:
            if t0 + (j - 1) * b + u < 0 or any(
                overlap(p, a, l, r - l) for l, r in current[j - 1]
            ):
                return None
    assert moved == keys
    v = [(p, y) for (p, j), y in starts.items()]
    assert all(0 <= y <= H - b for x, y in v)
    assert all(
        not (overlap(p, a, q, a) and overlap(y, b, z, b))
        for (p, y), (q, z) in combinations(v, 2)
    )
    assert all(
        not (overlap(p, a, q, b) and overlap(y, b, z, a))
        for p, y in v
        for q, z in horiz
    )
    return sorted(v)


def brute(W, H, a, b, t0, horiz, vert):
    choices = [
        range(max(0, t0 + j * b - b + 1), min(t0 + j * b, H - b) + 1) for x, j in vert
    ]
    for ys in product(*choices):
        v = [(p, y) for (p, j), y in zip(vert, ys)]
        if any(
            overlap(p, a, q, a) and overlap(y, b, z, b)
            for (p, y), (q, z) in combinations(v, 2)
        ):
            continue
        if any(
            overlap(p, a, q, b) and overlap(y, b, z, a) for p, y in v for q, z in horiz
        ):
            continue
        return True
    return False


def independent_subsets(points, w, h):
    def rec(pos, selected):
        yield tuple(selected)
        for idx in range(pos, len(points)):
            p, y = points[idx]
            if all(
                not (overlap(p, w, q, w) and overlap(y, h, z, h)) for q, z in selected
            ):
                yield from rec(idx + 1, selected + [(p, y)])

    return rec(0, [])


def contributions(W, H, a, b, terms):
    """One-dimensional affine maps. Keep repeated fibers and signed terms."""
    for weight, count, x, y, dx, dy in terms:
        for i in range(count):
            p, q = x + i * dx, y + i * dy
            if 0 <= p <= W - b and 0 <= q <= H - a:
                yield p, q, weight


def greatest(low, high, predicate):
    """Last true point of a finite nonempty prefix."""
    assert predicate(low)
    while low < high:
        mid = (low + high + 1) // 2
        if predicate(mid):
            low = mid
        else:
            high = mid - 1
    return low


def signed_completion(W, H, a, b, t0, terms, slots):
    """Expand small term domains, then evaluate the signed sums from the proof."""
    data = list(contributions(W, H, a, b, terms))
    m = sum(c for _, _, c in data)
    pairs = list(product(data, repeat=2))
    if m != sum(c * d for (x, y, c), (p, q, d) in pairs if x == p and y == q):
        return "anchor", None
    # For an ordered anchor pair the number of pairs of equal covered cells
    # is precisely the area of the intersection of the two rectangles.
    second = sum(
        c * d * max(0, b - abs(x - p)) * max(0, a - abs(y - q))
        for (x, y, c), (p, q, d) in pairs
    )
    if second != m * a * b:
        return "cell", None

    lower, upper, pred = {}, {}, {}
    for v in sorted(slots, key=lambda pair: pair[1]):
        x, j = v
        row = t0 + b * j
        hits = [(y, c) for p, y, c in data if overlap(x, a, p, b)]
        if sum(c for y, c in hits if y <= row < y + a) > 0:
            return "sample", None
        lower[v] = [(max(1, b - row), 1)] + [
            (y + a + b - row, c) for y, c in hits if y + a <= row
        ]
        upper[v] = [(min(b, H - row), 1)] + [(y - row, c) for y, c in hits if y > row]
        pred[v] = {v}
        for u in slots:
            if u[1] == j - 1 and abs(u[0] - x) < a:
                pred[v].update(pred[u])

    vertical = []
    for v in slots:
        bounds = [term for u in pred[v] for term in lower[u]]
        # Test positivity only after summing all signed contributions.
        if sum(c * d for (lo, c), (hi, d) in product(bounds, upper[v]) if lo > hi) > 0:
            return "order", None
        tau = greatest(
            1, b, lambda z, bounds=bounds: sum(c for lo, c in bounds if lo >= z) > 0
        )
        x, j = v
        vertical.append((x, t0 + (j - 1) * b + tau))
    horizontal = []
    for index in range(m):
        x = greatest(
            0,
            W - b,
            lambda z, index=index: sum(c for p, q, c in data if p < z) <= index,
        )
        y = greatest(
            0,
            H - a,
            lambda z, x=x, index=index: (
                sum(c for p, q, c in data if (p, q) < (x, z)) <= index
            ),
        )
        horizontal.append((x, y))
    return "valid", (horizontal, vertical)


def direct_status(W, H, a, b, t0, terms, slots):
    """Combine identical legal anchors first. Search for missing heights directly."""
    weights = Counter()
    for weight, count, x0, y0, dx, dy in terms:
        for i in range(count):
            x, y = x0 + dx * i, y0 + dy * i
            if x >= 0 and y >= 0 and x + b <= W and y + a <= H:
                weights[x, y] += weight
    if any(z not in (0, 1) for z in weights.values()):
        return "anchor", None
    horizontal = sorted(p for p in weights if weights[p])
    if any(
        overlap(x, b, p, b) and overlap(y, a, q, a)
        for (x, y), (p, q) in combinations(horizontal, 2)
    ):
        return "cell", None
    if any(
        overlap(x, a, p, b) and q <= t0 + b * j < q + a
        for x, j in slots
        for p, q in horizontal
    ):
        return "sample", None
    if not brute(W, H, a, b, t0, horizontal, slots):
        return "order", None
    return "valid", horizontal


def check_signed():
    rng = Random(928572)
    counts = Counter()
    # The full completion has two accessible tiles even for a threshold of one.
    terms = [(1, 2, 0, 0, 3, 0)]
    assert signed_completion(6, 4, 2, 3, 0, terms, []) == (
        "valid",
        ([(0, 0), (3, 0)], []),
    )
    # Both staircases, including the common vertical block, in the final figure.
    terms = [(1, 4, 2, 6, 2, -2), (1, 4, 11, 19, 2, -2)]
    slots = [(11 + 2 * k, 1) for k in range(4)]
    status, layout = signed_completion(28, 21, 2, 11, 0, terms, slots)
    assert status == "valid" and layout[1] == [
        (11 + 2 * k, 8 - 2 * k) for k in range(4)
    ]

    for case in range(1500):
        a = rng.randint(1, 2)
        b = rng.randint(a + 1, 4)
        W, H = rng.randint(b, 2 * b + 1), rng.randint(b, 2 * b + 1)
        t0 = rng.randrange(b)
        slots = []
        for _ in range(5):
            x = rng.randint(0, W - a)
            j = rng.randint(0, (H - 1 - t0) // b)
            if all(k != j or abs(x - p) >= a for p, k in slots):
                slots.append((x, j))

        # A reversed traversal cancels a signed range even if some images
        # are illegal. A constant map may contribute several copies.
        n = rng.randint(1, 5)
        x, y = rng.randint(-1, W - b + 1), rng.randint(-1, H - a + 1)
        u, v = rng.randint(-1, 1), rng.randint(-1, 1)
        terms = [(2, n, x, y, u, v), (-2, n, x + (n - 1) * u, y + (n - 1) * v, -u, -v)]
        p, q = rng.randint(0, W - b), rng.randint(0, H - a)
        if case % 5 == 0:
            terms.append((rng.choice((-1, 2)), 1, p, q, 0, 0))
        elif case % 5 in (1, 2, 3):
            terms.extend(((1, 3, p, q, 0, 0), (-2, 1, p, q, 0, 0)))
            if case % 5 == 1:
                terms.append((1, 1, rng.randint(0, W - b), rng.randint(0, H - a), 0, 0))

        expected, horizontal = direct_status(W, H, a, b, t0, terms, slots)
        result, layout = signed_completion(W, H, a, b, t0, terms, slots)
        assert result == expected, (case, terms, slots, expected, result)
        counts[result] += 1
        if result == "valid":
            fixed, vertical = layout
            assert fixed == horizontal and len(vertical) == len(slots)
            cells = set()
            for (x, y), (p, j) in zip(vertical, slots):
                assert x == p and y <= t0 + j * b < y + b
            boxes = [(x, y, a, b) for x, y in vertical] + [
                (x, y, b, a) for x, y in fixed
            ]
            for x, y, w, d in boxes:
                assert 0 <= x <= W - w and 0 <= y <= H - d
                box = set(product(range(x, x + w), range(y, y + d)))
                assert cells.isdisjoint(box)
                cells.update(box)
    assert all(
        counts[outcome] for outcome in ("valid", "anchor", "cell", "sample", "order")
    )
    print("Signed terms and indexed completion", dict(counts))


def main():
    if not __debug__:
        raise RuntimeError("Run this audit without Python optimization")
    check_signed()
    counts = Counter()
    for W, H, a, b in [
        (3, 4, 1, 2),
        (4, 4, 2, 3),
        (5, 6, 2, 3),
        (6, 6, 2, 3),
        (5, 7, 3, 4),
    ]:
        Hs = list(
            independent_subsets(list(product(range(W - b + 1), range(H - a + 1))), b, a)
        )
        for t0 in range(b):
            Vs = list(
                independent_subsets(
                    list(product(range(W - a + 1), range((H - 1 - t0) // b + 1))), a, 1
                )
            )
            for h in Hs:
                for v in Vs:
                    if any(
                        overlap(p, a, q, b) and y <= t0 + j * b < y + a
                        for p, j in v
                        for q, y in h
                    ):
                        continue
                    ok = brute(W, H, a, b, t0, h, v)
                    have = test(W, H, a, b, t0, h, v, counts)
                    assert (have is not None) == ok, (W, H, a, b, t0, h, v, have, ok)
                    counts["exhaustive_yes" if ok else "exhaustive_no"] += 1
        print((W, H, a, b), dict(counts), flush=True)
    rnd = Random(6168123)
    for _ in range(500):
        a = rnd.randint(2, 6)
        b = rnd.randint(a + 1, 10)
        W, H = rnd.randint(2 * b, 6 * b), rnd.randint(3 * b, 8 * b)
        h, v = [], []
        for i in range(120):
            typ = rnd.randrange(3)
            w, d = (b, a) if typ == 0 else (a, b)
            x, y = rnd.randint(0, W - w), rnd.randint(0, H - d)
            if any(overlap(x, w, p, b) and overlap(y, d, q, a) for p, q in h):
                continue
            if any(overlap(x, w, p, a) and overlap(y, d, q, b) for p, q in v):
                continue
            (v if typ else h).append((x, y))
        t0 = rnd.randrange(b)
        init = [(x, (y + b - 1 - t0) // b) for x, y in v]
        fixed = test(W, H, a, b, t0, h, init, counts)
        assert fixed is not None
        counts["random"] += 1
        counts["retimed"] += fixed != sorted(v)
    print(dict(counts))


if __name__ == "__main__":
    main()
