"""Count all candidate projection profiles. The three tests are necessary."""

from collections import Counter


def classify(q, h, a, k, weights):
    s = weights.count(1)
    t = weights.count(2)
    c = len(weights) - k
    e = sum(max(0, weight - 2) for weight in weights)
    if q == 3:
        return 10 <= c <= 12 and a <= 7 + h
    if q == 4:
        return (
            4 <= c <= 9
            and 2 * c - 9 + e <= s <= 2 * c - 8
            and (c < 9 or (s == 9 and t >= 12) or (s == 10 and t >= 10))
        )
    if q == 5:
        if c == 4:
            return s == 0 and e <= 3 and t >= 10
        if c == 5:
            return s <= 2 and e <= s + 1 and len(weights) >= 14
        if c == 6:
            return (
                1 <= s <= 4
                and e <= s - 1
                and t >= 16 - 2 * s
                and (max(weights) <= 4 or (s == 4 and t >= 10 and max(weights) == 5))
            )
        return False
    if q == 6:
        return c == 3 and (h, a, k, weights) in (
            (5, 18, 7, (2,) * 3 + (3,) * 7),
            (6, 19, 6, (2,) * 3 + (3,) * 5 + (4,)),
            (6, 19, 6, (2,) * 3 + (3,) * 6),
            (6, 19, 6, (2,) * 2 + (3,) * 7),
        )
    return False


def main():
    counts = Counter()

    def visit(q, h, a, k, d, w, left):
        j = len(left)
        c = d - k
        if j == c + 1 and sum(left) < 8:
            return
        if j == c + 2 and sum(left) < 12:
            return
        if c >= 2 and k >= 5 and j == c + 5 and sum(left[: c - 2]) + sum(left[-2:]) < 8:
            return
        if j == d:
            if not classify(q, h, a, k, left):
                raise ArithmeticError((q, h, a, k, left))
            counts[q, c] += 1
            return
        for i in range(left[-1] if j else 1, w // (d - j) + 1):
            visit(q, h, a, k, d, w - i, left + (i,))

    for q in range(3, 8):
        for h in range(q + 1):
            for a in range(1, 2 + 2 * q + h):
                k = 25 - a
                for d in range(k, 46 - 5 * q - h):
                    visit(q, h, a, k, d, 50 - a - h, ())
    expected = {
        (3, 10): 5511,
        (3, 11): 2696,
        (3, 12): 979,
        (4, 4): 15,
        (4, 5): 20,
        (4, 6): 20,
        (4, 7): 20,
        (4, 8): 20,
        (4, 9): 15,
        (5, 4): 78,
        (5, 5): 120,
        (5, 6): 84,
        (6, 3): 4,
    }
    if counts != expected:
        raise ArithmeticError(counts)
    print("Candidate profiles", sum(counts.values()), sorted(counts.items()))


if __name__ == "__main__":
    main()
