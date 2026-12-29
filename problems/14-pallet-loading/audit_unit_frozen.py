"""Independent check of the two fixed grids per slab reduction.

A row is a nonempty interval [L,R) in a board of width U. For finite checks
some inputs omit the orthogonal-convexity promise. The equality uses only
the one-interval property of each row.
"""

from collections import Counter
from functools import cache
from itertools import groupby, product
from random import Random


def construct(U, rows):
    V = len(rows)
    W = U + 8
    bands = []
    j = 0
    cap = 0
    for (L, R), reps in groupby(rows):
        assert 0 <= L < R <= U
        size = len(list(reps))
        a = L + 4
        b = R + 4
        l = a % 4
        t = (W - b) % 4
        bands.append((j * 2, (j + size) * 2, l, a, b, t))
        j += size
    extra = []
    for index in (2, 5):
        for yes, group in groupby(bands, key=lambda z: z[index] >= 2):
            part = list(group)
            if yes:
                n = (part[-1][1] - part[0][0]) // 4
                cap += n
                for k in range(n):
                    extra.append((0 if index == 2 else W - 2, part[0][0] + 4 * k))
    return W, 2 * V, bands, cap, extra


def maximum(width, height, tile_height, free):
    """Whole rows of possible starts with all horizontal shifts allowed."""
    valid = []
    for j in range(height):
        choices = []
        for mask in range(1 << width):
            if mask & (mask << 1) or mask >> (width - 1):
                continue
            m = mask | (mask << 1)
            if mask and (
                j + tile_height > height
                or any(m & ~free[k] for k in range(j, j + tile_height))
            ):
                continue
            choices.append((mask.bit_count(), m))
        valid.append(choices)

    @cache
    def sweep(j, state):
        if j == height:
            return 0
        return max(
            c + sweep(j + 1, tuple(s | m for s in state[1:]) + (0,))
            for c, m in valid[j]
            if not m & state[0]
        )

    return sweep(0, (0,) * tile_height)


def fast_maximum(width, height, tile_height, free):
    admissible = []
    for j in range(height):
        allowed = 0
        if j + tile_height <= height:
            allowed = (1 << width) - 1
            for k in range(j, j + tile_height):
                allowed &= free[k]
        admissible.append(allowed)

    @cache
    def options(allowed):
        if not allowed:
            return ((0, 0),)
        b = allowed & -allowed
        out = options(allowed ^ b)
        if (b << 1) & allowed:
            out += tuple((m | 3 * b, c + 1) for m, c in options(allowed ^ (3 * b)))
        return out

    states = {(0,) * tile_height: 0}
    for use in admissible:
        new = {}
        for state, count in states.items():
            for m, c in options(use & ~state[0]):
                dest = tuple(s | m for s in state[1:]) + (0,)
                new[dest] = max(new.get(dest, 0), count + c)
        states = new
    return max(states.values())


def test(U, rows, counts, slow=False):
    W, H, bands, cap, extra = construct(U, rows)
    free = [(1 << W) - 1 for _ in range(H)]
    margins = [0, 0]
    for y, t, l, a, b, r in bands:
        assert 0 <= l <= 3 and 0 <= r <= 3
        assert l < a < b < W - r and (a - l) % 4 == 0 and (W - b - r) % 4 == 0
        assert (t - y) % 2 == 0
        for j in range(y, t):
            free[j] ^= ((1 << a) - (1 << l)) | ((1 << (W - r)) - (1 << b))
    for x, y in extra:
        assert all(free[j] & (3 << x) == 3 << x for j in range(y, y + 4))
        margins[int(x > 0)] += 1
    old = [(1 << r) - (1 << l) for l, r in rows]
    left = fast_maximum(U, len(rows), 2, old)
    right = fast_maximum(W, H, 4, free)
    if slow:
        assert left == maximum(U, len(rows), 2, old)
        assert right == maximum(W, H, 4, free)
    assert right == left + cap
    counts["comparisons"] += 1
    counts["nonzero_in_three_bands"] += bool(left and min(margins))
    counts["odd_prescriptions"] += any(l % 2 or b % 2 for _, _, l, _, b, _ in bands)
    counts["side_boxes"] += cap
    return left, right


def run():
    counts = Counter()
    check = test(6, [(0, 4), (0, 4), (1, 6), (2, 6), (2, 6)], counts, True)
    assert check == (4, 6)
    for U, V in ((4, 3), (3, 4), (5, 3)):
        choices = [(l, r) for l in range(U) for r in range(l + 1, U + 1)]
        for rows in product(choices, repeat=V):
            test(U, rows, counts)
    rng = Random(467385)
    for i in range(180):
        U = rng.randint(4, 8)
        V = rng.randint(3, 7)
        choices = [(l, r) for l in range(U) for r in range(l + 1, U + 1)]
        test(U, [rng.choice(choices) for _ in range(V)], counts)
    print("Independent expanded row schedules", dict(counts))


if __name__ == "__main__":
    run()
