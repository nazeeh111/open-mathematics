"""Count all candidate projection profiles. The three tests are necessary."""

from collections import Counter


def classify(q, h, a, k, weights):
    s = weights.count(1)
    t = weights.count(2)
    c = len(weights) - k
    e = sum(max(0, weight - 2) for weight in weights)
    if q == 3:
        return 10 <= c <= 13 and k >= 16
    if q == 4:
        if c <= 9:
            return (4 <= c and 2*c-9+e <= s <= 2*c-8 and k >= 13
                    and (c != 9 or (s == 9 and t >= 13) or (s == 10 and t >= 11)))
        return (c == 10 and k == 17-h and
                (s > 13 or (s == 13 and e <= 2 and t >= 8 and (max(weights)<4 or t>=9))
                or (s == 12 and e <= 1 and t >= 10) or (s == 11 and e == 0 and t >= 12)))
    if q == 5:
        if c == 4:
            return s == 0 and e <= 3 and t >= 11
        if c == 5:
            return s <= 2 and e <= s + 1 and t >= 14 - 2*s
        if c == 6:
            return (1 <= s <= 4 and e <= s-1 and t >= 17 - 2*s
                    and (max(weights) <= 4 or (s == 4 and t >= 10 and max(weights) == 5)))
        return c == 7 and 3 <= s <= 6 and e <= s-3 and t >= 20-2*s
    if q == 6:
        if c == 3:
            return weights == (2,)*3 + (3,)*7
        if c == 4 and not s:
            return (t >= 6 and e <= 5 and
                    (t != 6 or weights[6:] == (3,)*5) and
                    (t != 7 or weights[7:] in ((3,)*4, (3,)*5, (3,)*3+(4,))) and
                    (t != 8 or max(weights) <= 5))
        return (c == 4 and k == 7 and 1 <= s <= 3 and
                weights == (1,)*s + (2,)*(6-2*s) + (3,)*(5+s))
    return q == 7 and c == 1 and weights[:2] in ((3,5),(4,4)) and (
        (k == 4 and sum(weights) <= 23 and weights[2] <= 5) or
        (k == 5 and sum(weights) <= 25 and weights[2] == 4))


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
                k = 26 - a
                for d in range(k, 48 - 5 * q - h):
                    visit(q, h, a, k, d, 52 - a - h, ())
    expected = {
        (3, 10): 9920,
        (3, 11): 5511,
        (3, 12): 2696,
        (3, 13): 979,
        (4, 9): 20,
        (4, 8): 20,
        (4, 7): 20,
        (4, 6): 20,
        (4, 5): 20,
        (4, 4): 15,
        (4, 10): 2752,
        (5, 4): 84,
        (5, 5): 138,
        (5, 6): 126,
        (5, 7): 84,
        (6, 4): 136,
        (6, 3): 1,
        (7, 1): 10,
    }
    if counts != expected:
        raise ArithmeticError(counts)
    print("Candidate profiles", sum(counts.values()), sorted(counts.items()))


if __name__ == "__main__":
    main()
