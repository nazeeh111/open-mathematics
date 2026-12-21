"""Projection with fourteen exclusions. Exact arithmetic, Python 3.10+."""

from itertools import combinations, permutations, product
from math import prod

POINTS = tuple(
    v for v in product(range(5), repeat=3) if any(v) and next(t for t in v if t) == 1
)
BASIS = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
DOT = {v: tuple(sum(a * b for a, b in zip(v, x)) % 5 for x in POINTS) for v in POINTS}
OTHER = tuple(v for v in POINTS if v not in BASIS)


def test(weights):
    """Fix the first three (heaviest) points to the coordinate basis."""
    size = len(weights)
    heavy = tuple(i for i, w in enumerate(weights) if w == 3)
    pairs = tuple(i for i, w in enumerate(weights) if w == 2)
    retained = direct = special = 0
    for rest in permutations(OTHER, size - 3):
        columns = [DOT[v] for v in BASIS + rest]
        if any(
            sum(w for w, a in zip(weights, row) if a == 0) > 6 for row in zip(*columns)
        ):
            continue
        retained += 1

        def good(i, j, columns=columns):
            # Power sum divided by 4, which does not affect nonvanishing.
            e = [w - int(s == i) - int(s == j) for s, w in enumerate(weights)]
            return (
                sum(prod(x**a for x, a in zip(row, e)) for row in zip(*columns)) % 5
                != 0
            )

        if any(good(i, i) for i in heavy):
            direct += 1
        elif len(pairs) == 4 and all(good(i, j) for i, j in combinations(pairs, 2)):
            if any(good(i, j) for i in pairs for j in heavy):
                raise ArithmeticError("nonzero mixed coefficient")
            special += 1
        else:
            raise ArithmeticError((weights, rest))
    return retained, direct, special


def main():
    for pattern, expected in (
        ("33332", (96, 96, 0)),
        ("333311", (480, 480, 0)),
        ("333221", (1344, 1344, 0)),
        ("332222", (480, 384, 96)),
    ):
        result = test(tuple(map(int, pattern)))
        if result != expected:
            raise ArithmeticError(result)
        print(pattern, *result)


if __name__ == "__main__":
    main()
