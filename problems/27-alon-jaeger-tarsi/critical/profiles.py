"""Actual projection multiplicities and the last affine sumset."""

from collections import Counter
from itertools import product


def profiles(rank, surplus, pencil):
    length = 2 * rank + surplus
    counts = Counter()
    tail = set()

    def visit(q, h, k, d, supply, pos):
        c = d - k
        j = len(pos)
        if j == c + 1 and sum(pos) < 8:
            return
        if j == c + 2 and sum(pos) < pencil:
            return
        if c >= 2 and j == c + 5 and sum(pos[: c - 2]) + sum(pos[-2:]) < 8:
            return
        if j < d:
            for x in range(pos[-1] if pos else 1, supply // (d - j) + 1):
                visit(q, h, k, d, supply - x, pos + (x,))
            return
        counts[q] += 1
        if rank == 10:
            ok = q == 3 or (q, h, k, sum(pos), max(pos)) == (2, 2, 3, 14, 3)
            if q == 2:
                tail.add("".join(map(str, pos)))
        elif rank == 15:
            if q == 4:
                ok = k == 6 - h and c == 1 and k in (2, 3)
                if k == 2 and (pos[0] + pos[1] > 8 or pos[2] == 7):
                    tail.add("".join(map(str, pos)))
            else:
                ok = (
                    q == 3
                    and k == 8 - h
                    and c == 4
                    and min(pos) == 2
                    and sum(pos) <= 2 * d + 1
                )
        else:
            s = pos.count(1)
            e = sum(max(0, x - 2) for x in pos)
            if q == 2:
                ok = c in (10, 11) and sum(pos) <= 2 * k + 6
            elif q == 3:
                ok = k == 13 - h and 4 <= c <= 8 and s == 2 * c - 8 and not e
            elif q == 4:
                ok = 4 <= c <= 5 and 2 * c - 10 + e <= s <= 2 * c - 8
            else:
                ok = (q, h, k) == (5, 5, 4)
                tail.add("".join(map(str, pos)))
        if not ok:
            raise ArithmeticError((rank, q, h, k, d, pos))

    for q in range(2, length // 5):
        for h in range(q + 1):
            for a in range(1, min(1 + 2 * q + h, rank - 1) + 1):
                k = rank - a
                for d in range(k, length - 4 - 5 * q - h):
                    visit(q, h, k, d, length - a - h, ())
    # A full contraction in rank ten is treated cohomologically.
    print(rank, sorted(counts.items()), sorted(tail))
    return dict(counts), tail


def lists():
    # Allowed list of size four in direction (1,0), and two-element
    # lists on the other four finite slopes, after translation.
    counts = Counter()
    for steps in product((1, 2), repeat=4):
        reach = {(x, 0) for x in range(4)}
        for t, a in enumerate(steps, 1):
            reach |= {((x + a) % 5, (y + t * a) % 5) for x, y in reach}
        counts[len(reach)] += 1
    print("sumset sizes", sorted(counts.items()))
    if counts != {23: 2, 25: 14}:
        raise ArithmeticError(counts)


def main():
    for args, expected in (
        ((10, 3, 11), ({2: 4, 3: 5}, {"113333", "122333", "222233", "23333"})),
        (
            (15, 2, 12),
            ({3: 8, 4: 16}, {"455", "177", "267", "357", "366", "447", "456", "555"}),
        ),
        (
            (20, 1, 12),
            (
                {2: 1165, 3: 20, 4: 65, 5: 8},
                {
                    "44444",
                    "333333",
                    "333334",
                    "134444",
                    "224444",
                    "233444",
                    "333335",
                    "333344",
                },
            ),
        ),
    ):
        result = profiles(*args)
        if result != expected:
            raise ArithmeticError(result)
    lists()


if __name__ == "__main__":
    main()
