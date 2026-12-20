"""Exact tests of two tempting reductions of the interpolation argument."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

base = Path(__file__).resolve().parent
aux = run_path(str(base / "check.py"))
read = aux["read"]
S = aux["S"]
U = aux["U"]


def require(test, what):
    if not test:
        raise ValueError(what)


def spline(v, i, z, t):
    x = i + t - z
    k = int(x // 1)
    s = x - k
    l, b, r = (
        v[m] if 0 <= m < len(v) else v[0] if m < 0 else v[-1] + (m - len(v) + 1) * U
        for m in range(k - 1, k + 2)
    )
    value = ((1 - s) ** 2 * (b + l) + 4 * s * (1 - s) * b + s**2 * (b + r)) / 2
    grad = (1 - s) * (b - l) + s * (r - b)
    return value, grad


def test(left, right, i, lc, rc, p):
    def ordinates(a, d):
        u, g = spline(a, i, d, F(0))
        v, h = spline(a, i, d, F(1))
        half, _ = spline(a, i, d, F(1, 2))
        return u, v, u + g / 2, v - h / 2, half

    a = ordinates(left, lc)
    b = ordinates(right, rc)
    x, y, l, r, z = [((3 - p) * u + p * v) / 3 for u, v in zip(a, b)]
    mixed = ((3 - p) * max(a[2:4]) + p * max(b[2:4])) / 3
    old = (x + 2 * max(l, r) + y) / 4
    fixed = (x + 2 * mixed + y) / 4
    require(z <= fixed, "independent middle coefficients")
    return z - old, fixed - z


def example():
    # The relevant stencils lie strictly inside the row.
    v = [F(x, 18) for x in (0, 0, 1, 2, 5, 8, 11)]
    error, slack = test(v, v, 3, F(5, 4), F(3, 4), 1)
    require(error == F(1, 864), "two translated quadratic pieces")
    print("Defect at midpoint with one common middle choice", error)
    print("Slack after separate maximization", slack)


def search():
    for group in [0, 19, 26]:
        l, u, j, R, J, n, mu, prices, knots, data = read(
            base / "data" / f"solver{group}.txt"
        )
        for part in range(n):
            for k, key in [(l, 3), (u, 4)]:
                for p in (1, 2):
                    for i in range(2 * J + R // 2 + 3):
                        # Opposite curvature jumps are necessary.
                        a, b = data[2 * part + p], data[2 * part + p - 1]
                        x, y = knots[part][key], knots[part + 1][key]

                        def jump(v, d):
                            e = i - d // S
                            t = [aux["extend"](v, h) for h in (e - 2, e - 1, e, e + 1)]
                            return t[3] - 3 * t[2] + 3 * t[1] - t[0]

                        if jump(a, x) * jump(b, y) >= 0:
                            continue
                        error, slack = test(a, b, i, F(x, S), F(y, S), p)
                        if error > 0:
                            print(
                                "Band, interval, capacity, p and cell",
                                group,
                                part,
                                k,
                                p,
                                i,
                            )
                            print(
                                "Physical defect and corrected slack",
                                error / (R * U),
                                slack / (R * U),
                            )
                            return
    raise ValueError("no failure found")


if __name__ == "__main__":
    example()
    search()
