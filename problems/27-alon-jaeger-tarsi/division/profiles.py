"""Count all candidate projection profiles. The three tests are necessary."""

from collections import Counter


def classify(q, h, a, k, weights):
    s = weights.count(1)
    t = weights.count(2)
    c = len(weights) - k
    e = sum(max(0, weight - 2) for weight in weights)
    if q == 3:
        return 10 <= c <= 14 and k >= 17
    if q == 4:
        if c <= 9:
            return (4 <= c and 2*c-9+e <= s <= 2*c-8 and 14 <= k <= 19
                    and t >= 3*c+5-2*s and e <= 1)
        if c == 10:
            return 18 <= k+h <= 19 and e <= s-11 and t >= 35-2*s
        return (c == 11 and k+h == 18 and e <= s-13 and t >= 38-2*s
                and (s != 15 or t != 8 or weights[-2:] == (3, 3)))
    if q == 5:
        return (4 <= c <= 8 and 11 <= k <= 19 and 2*c-11+e <= s <= 2*c-8
                and t >= 3*c-2*s and (c != 8 or k+h == 16))
    if q == 6:
        if c == 4:
            return (s == 0 and t >= 7 and e <= 5
                    and (t != 7 or weights.count(3) >= 4)
                    and (t != 8 or max(weights) <= 5))
        return (c == 5 and k+h == 14 and s <= 2 and e <= s+3 and t >= 10-2*s
                and (s+t >= 9 or weights == (1,)*2 + (2,)*6 + (3,)*5))
    return (q == 7 and c in (1, 2) and k in (5, 6)
            and (k != 5 or h == 7) and sum(weights) <= 2*k+15)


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
                k = 27 - a
                for d in range(k, 50 - 5 * q - h):
                    visit(q, h, a, k, d, 54 - a - h, ())
    expected = {
        (3, 10): 16595,
        (3, 11): 9920,
        (3, 12): 5511,
        (3, 13): 2696,
        (3, 14): 979,
        (4, 4): 15,
        (4, 5): 20,
        (4, 6): 20,
        (4, 7): 20,
        (4, 8): 20,
        (4, 9): 20,
        (4, 10): 7384,
        (4, 11): 2752,
        (5, 4): 84,
        (5, 5): 144,
        (5, 6): 144,
        (5, 7): 126,
        (5, 8): 84,
        (6, 4): 217,
        (6, 5): 266,
        (7, 1): 2,
        (7, 2): 19,
    }
    if counts != expected:
        raise ArithmeticError(counts)
    print("Candidate profiles", sum(counts.values()), sorted(counts.items()))


if __name__ == "__main__":
    main()
