"""Independent rational interpolation of the polynomial inequalities.

This program reads no proof tables. It checks the two cuboids in
Bernstein coordinates and proves the half-line estimates by restricting
a polynomial after a fractional-linear change of variable.
"""

from fractions import Fraction as F
from itertools import product
from math import comb, factorial


def solve(rows):
    """Return the last column after Gauss--Jordan elimination."""
    n = len(rows)
    for i in range(n):
        j = next(j for j in range(i, n) if rows[j][i])
        rows[j], rows[i] = rows[i], rows[j]
        s = rows[i][i]
        rows[i] = [x / s for x in rows[i]]
        for j in range(n):
            if j != i:
                t = rows[j][i]
                rows[j] = [x - t * y for x, y in zip(rows[j], rows[i])]
    return [row[-1] for row in rows]


def bernstein(samples):
    n = len(samples) - 1
    rows = []
    for i, b in enumerate(samples):
        x = F(i, n)
        rows.append(
            [comb(n, j) * x**j * (1 - x) ** (n - j) for j in range(n + 1)] + [b]
        )
    return solve(rows)


def check_shape():
    def value(t, n, P, C):
        # Compute at x=t/(1-t), homogeneous degree 2n. Constant-first
        # coefficients of P, including zero leading coefficients.
        return C * sum(
            t ** (2 * i) * (1 - t) ** (2 * n - 2 * i) / (2**i * factorial(i))
            for i in range(n + 1)
        ) - F(2, 5) * sum(x * t**i * (1 - t) ** (2 * n - i) for i, x in enumerate(P))

    def pdfpolys():
        for s in (1, -1):
            a = "+" if s == 1 else "-"
            c = F(s, 27)
            yield "third" + a, [0, 3 * s, 0, -s], F(14, 25)
            yield "upper" + a, [-1, -15 * c, 1, 10 * c, 0, -c], F(11, 50)
            yield "lower" + a, [1, -15 * c, -1, 10 * c, 0, -c], F(43, 100)
            yield "leading" + a, [F(1, 2), F(6 + 3 * s, 21), 0, F(-s, 21)], F(13, 50)
            for u, cost in ((1, F(108, 25)), (3, F(2052, 125))):
                g = 2 * u + 3 * s
                yield "low" + str(u) + a, [0, 0, g * g, 0, -2 * g * s, 0, 1], cost

    for name, P, C in pdfpolys():
        n = 5
        B = 16
        coefficients = []
        for j in range(B):
            co = bernstein(
                [value(F(j * 2 * n + i, B * 2 * n), n, P, C) for i in range(2 * n + 1)]
            )
            coefficients.extend(co)
        assert len(coefficients) == 176
        assert min(coefficients) > 0, (name, min(coefficients))
        print("Gaussian", name, len(coefficients), min(coefficients))


def value(low, u, t, g):
    # Compute (allowance minus charges)/u with a continuous extension at zero.
    # x=p/u and y=c/u.
    x, y = (t, F(1)) if low else (F(1), t)
    p, c = u * x, u * y
    eta = 1 - p
    Y = eta * g + p * (1 - g)
    Z = eta + p * (1 - g) ** 2
    A = F(11, 50)
    B = F(43, 100)
    h = F(4, 7)
    risk = (
        g
        * g
        * (
            A * x * (p**3 + eta**3) / 24
            + B * c * x * Y / 4
            + A * F(3, 5) * c * y * Z / 4
        )
    )
    risk += y * p * g * (1 - g) / 15
    risk += c * F(14, 25) * h * g * g * ((1 - t) * Z + x * (1 - g) * (eta + p * g)) / 12
    risk += x * g * (p * p + eta * eta + 3 * c * (1 - g)) / 30
    risk += (
        h
        * h
        * g**3
        * y
        * p
        * (1 - p * g + 3 * c * (1 - g) * (1 + eta * g - p * g))
        / 30
    )
    return F(54 + 43 * c, 1000) - risk - (1 - x) * F(15 + 42 * p, 1000)


def interpolate(low, d):
    n, m, b = d
    points = list(product(range(n + 1), range(m + 1), range(b + 1)))
    table = {ix: value(low, *(F(i, j) for i, j in zip(ix, d))) for ix in points}
    for k in (2, 1, 0):
        for point in points:
            if point[k] != 0:
                continue
            line = [point[:k] + (j,) + point[k + 1 :] for j in range(d[k] + 1)]
            for pos, z in zip(line, bernstein([table[x] for x in line])):
                table[pos] = z
    return table


def main():
    check_shape()
    for low, d in [(True, (3, 5, 7)), (False, (3, 2, 7))]:
        a = interpolate(low, d)
        ix = min(a, key=a.get)
        assert min(a.values()) > 0
        print("Cube", "p<=c" if low else "p>=c", len(a), a[ix], ix)
        for triple in [(F(1, 3), F(1, 4), F(1, 5)), (F(7, 8), F(9, 10), F(11, 12))]:

            def basis(ix, d=d, triple=triple):
                res = F(1)
                for i, n, x in zip(ix, d, triple):
                    res *= comb(n, i) * x**i * (1 - x) ** (n - i)
                return res

            assert sum(q * basis(idx) for idx, q in a.items()) == value(low, *triple)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use python3 -I -B alternate.py")
    main()
