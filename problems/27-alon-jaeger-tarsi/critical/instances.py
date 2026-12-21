"""Test the actual two-basis formulations with additional labels."""

from itertools import combinations
from random import Random


def full_rank(rows):
    a = [list(x) for x in rows]
    n = len(a)
    for i in range(n):
        j = next((j for j in range(i, n) if a[j][i]), None)
        if j is None:
            return False
        a[i], a[j] = a[j], a[i]
        pivot = a[i]
        for j in range(i + 1, n):
            if a[j][i]:
                b = a[j]
                a[j] = [
                    (u * pivot[i] - v * b[i]) % 5 for u, v in zip(b, pivot, strict=True)
                ]
    return True


def instance(n, b):
    rg = Random(20261220 + n)
    rows = [tuple(int(i == j) for i in range(n)) for j in range(n)]

    def draw(low=0):
        return tuple(rg.randrange(low, 5) for _ in range(n))

    while not full_rank(a := [draw() for _ in range(n)]):
        pass
    rows += a + [draw() for _ in range(b)]
    # A proper flat with over twice its rank in labels would spoil some
    # 2n-sublist. Exhibit two disjoint bases in each of these sublists.
    count = 0
    for omit in combinations(range(2 * n + b), b):
        rest = [v for i, v in enumerate(rows) if i not in omit]
        for _ in range(128):
            if full_rank(rest[:n]) and full_rank(rest[n:]):
                count += 1
                break
            rg.shuffle(rest)
        else:
            raise ArithmeticError((n, b, omit))

    for _ in range(100000):
        x = draw(1)
        values = tuple(
            sum(v * y for v, y in zip(row, x, strict=True)) % 5 for row in rows
        )
        if all(values):
            break
    else:
        raise ArithmeticError((n, b, "witness"))
    ax = tuple(sum(a[i][j] * x[j] for j in range(n)) % 5 for i in range(n))
    if values[: 2 * n] != x + ax or min(x + ax) == 0:
        raise ArithmeticError("matrix check")
    print("Rank", n, "surplus", b, "partitions certified", count)
    print("x", x, "Ax", ax, "extra", values[2 * n :])


if __name__ == "__main__":
    instance(10, 3)
    instance(15, 2)
    instance(20, 1)
