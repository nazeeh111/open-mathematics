"""Two checks on six lists and a sumset on four directions, over F_5."""

from itertools import product


def multiply(f, v):
    # Monomials are base-three integers. Reduce modulo each Y_i^3.
    result = {}
    for m, c in f.items():
        for i, a in enumerate(v):
            unit = 3**i
            if a and (m // unit) % 3 < 2:
                result[m + unit] = (result.get(m + unit, 0) + a * c) % 5
    return {m: c for m, c in result.items() if c}


def check(pattern):
    points = [(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)]
    columns = [p for p, n in zip(points, pattern) for _ in range(int(n))]
    rows = list(zip(*columns, strict=True))
    f = {0: 1}
    for v in rows:
        for _ in range(4):
            f = multiply(f, v)
    count = 0
    for h in product(range(5), repeat=6):
        if h[0] or h[int(pattern[0])] or next((x for x in h if x), 0) != 1:
            continue
        if not multiply(multiply(f, h), h):
            raise ArithmeticError((pattern, h))
        count += 1
    print(pattern, count)


def sums(t):
    columns = [(0, 1), (1, 0), (1, 1), (1, t)]
    counts = []
    for a, b, c in product((1, 2), repeat=3):
        values = {(0, 0)}
        for (u, v), n, d in zip(columns, (4, 3, 2, 2), (1, a, b, c), strict=True):
            values = {((x + i*d*u) % 5, (y + i*d*v) % 5)
                      for x, y in values for i in range(n)}
        counts.append(len(values))
    print(t, min(counts), len(counts))


if __name__ == "__main__":
    for name in ("33", "321", "3111", "222", "2211", "221001", "21111", "111111"):
        check(name)
    for t in range(2, 5):
        sums(t)
