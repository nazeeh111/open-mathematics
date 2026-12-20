"""Projection profiles in dimension 24 and the six directions on a line."""

from collections import Counter
from itertools import product


def six():
    points = [(1, t) for t in range(5)] + [(0, 1)]
    counts = Counter()
    for steps in product((1, 2), repeat=6):
        reach = {(0, 0)}
        for (a, b), u in zip(points, steps, strict=True):
            reach |= {((x + a * u) % 5, (y + b * u) % 5) for x, y in reach}
        counts[len(reach)] += 1
    if counts != {22: 24, 25: 40}:
        raise ArithmeticError(counts)
    print("Binary sums on six directions", sorted(counts.items()))


def profiles():
    """Count actual weights, allowing unused positions and degrees."""
    found = Counter()

    def visit(q, h, a, k, d, supply, pos):
        c = d - k
        j = len(pos)
        if j == c + 1 and sum(pos) < 8:
            return
        if j == c + 2 and sum(pos) < 12:
            return
        if c >= 2 and j == c + 5 and sum(pos[: c - 2]) + sum(pos[-2:]) < 8:
            return
        if j < d:
            for x in range(pos[-1] if pos else 1, supply // (d - j) + 1):
                visit(q, h, a, k, d, supply - x, pos + (x,))
            return
        found[q, c] += 1
        n = pos.count(1)
        e = sum(max(0, y - 2) for y in pos)
        if q == 3:
            ok = c in (10, 11) and 6 + h <= a <= 7 + h
        elif q == 4:
            ok = 4 <= c <= 8 and 2 * c - 9 + e <= n <= 2 * c - 8
        elif q == 5:
            ok = 4 <= c <= 5 and 2 * c - 11 + e <= n <= 2 * c - 8
        else:
            ok = (q, h, k, c) == (6, 6, 5, 2) and pos in (
                (3,) * 6 + (5,),
                (3,) * 5 + (4, 4),
            )
        if not ok:
            raise ArithmeticError((q, h, a, k, d, pos))

    for q in range(3, 7):
        for h in range(q + 1):
            for a in range(1, 2 + 2 * q + h):
                k = 24 - a
                for d in range(k, 44 - 5 * q - h):
                    visit(q, h, a, k, d, 48 - a - h, ())
    expected = {
        (3, 10): 2696,
        (3, 11): 979,
        (4, 4): 15,
        (4, 5): 20,
        (4, 6): 20,
        (4, 7): 20,
        (4, 8): 15,
        (5, 4): 66,
        (5, 5): 78,
        (6, 2): 2,
    }
    if found != expected:
        raise ArithmeticError(found)
    print("Profiles", sum(found.values()), sorted(found.items()))


if __name__ == "__main__":
    profiles()
    six()
