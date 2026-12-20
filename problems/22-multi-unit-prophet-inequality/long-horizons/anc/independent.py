"""Independent verification by local curvature sums and one power test.

This reads just the integer ordinates and parameters. The price polygons,
logarithm witnesses, primary test formulas and packed words are unused.
"""

from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
import sys

F = Fraction
M = 125000
S = 10**6
T = 10**8
U = 10**11
UNIT = 10**14
V = 10**18


def require(test, field):
    if not test:
        raise ValueError(field)


def lower(x):
    return F(isqrt(x.numerator * V**2 // x.denominator), V)


def log_ratio(x, y):
    # Lower bound for log(y/x) for y>=x>0.
    v = (y - x) * V // (y + x)
    w = v
    z = 0
    for k in range(17):
        z += w // (2 * k + 1)
        w = (w * v // V) * v // V
    return 2 * z


def negative_log(x):
    i = 0
    while 2 * x < T:
        x *= 2
        i += 1
    return log_ratio(x, T) + i * log_ratio(1, 2)


def ceiling(x, y):
    return (x + y - 1) // y


def curvatures(a):
    steps = [0] + [y - x for x, y in zip(a, a[1:])] + [U]
    delta = [y - x for x, y in zip(steps, steps[1:])]
    require(min(delta) >= 0, "negative curvature")
    return delta


def remainder(delta, n, v):
    # A left edge is an integral of a triangular weight times curvature.
    # The middle coefficient uses the larger of two one-sided bounds.
    m = len(delta)
    whole, r = divmod(v, S)
    edges = []
    areas = []
    for i in range(n + 1):
        first = max(i - whole, 0)
        stop = min(m, i)
        area = 0
        weight = 0
        for cell in range(first, stop):
            mass = S * delta[cell]
            area += mass
            weight += (2 * v - S * (2 * (i - cell) - 1)) * mass
        cell = i - whole - 1
        if 0 <= cell < m:
            area += r * delta[cell]
            weight += r * r * delta[cell]
        edges.append(weight)
        areas.append(area)
    values = []
    for i in range(n):
        c = v * delta[i] if i < m else 0
        values.append(edges[i])
        values.append(
            max(edges[i] + S * (c - areas[i]), edges[i + 1] - S * (c - areas[i + 1]))
        )
    return values


def controls(a, n):
    # Twice each left and middle coefficient. The negative tail
    # has zero slope. The right tail has fixed slope U.
    b = [a[0]] + a + [a[-1] + k * U for k in range(1, n - len(a) + 1)]
    return [v for i in range(n) for v in (b[i] + b[i + 1], 2 * b[i + 1])]


def verify(path):
    raw = iter(path.read_text().splitlines())
    l, u, j, R, J, n, mu, lines = map(int, next(raw).split())
    require(
        5 <= l <= u <= 4449
        and 2 <= j <= M
        and 0 < mu
        and 2 * J + 1 <= 4 * R
        and J >= 1
        and n > 0,
        "parameters",
    )
    for _ in range(lines):
        next(raw)
    knots = [tuple(map(int, next(raw).split())) for _ in range(n + 1)]
    profiles = [list(map(int, next(raw).split())) for _ in range(2 * n + 1)]
    require(next(raw, None) is None, "extra data")
    require(knots[0][0] == 0 and knots[-1][0] == T, "time span")
    shift = 800 * (1 + 2 * (isqrt(u - 1) + 1))
    for i, (tick, _, g, v, w) in enumerate(knots):
        require(
            0 <= g <= S
            and 0 <= v
            and 0 <= w
            and min(v * v * l, w * w * u) >= (R * g) ** 2,
            "translation upper bound",
        )
        if not i or knots[i - 1][0] < shift:
            require(g == S, "constant section")
        elif tick > shift:
            y = tick - shift
            require(
                g * T * V >= S * ((T - y) * V - y * negative_log(y)),
                "logarithmic profile",
            )
    for a in profiles:
        require(len(a) == 2 * J + 1 and min(a) >= 0 and a[-1] >= J * U, "tails")
    curves = [curvatures(a) for a in profiles]
    dx = len(profiles[0]) + R // 2 + 3
    testcount = 0
    active = 0
    variation = F(0)
    previous = None
    ords = [controls(a, dx) for a in profiles]
    amp = (u - l) ** 2 + 16 * l * u
    common = 6 * 16 * l * u * R * U * S * S
    lhs = (j - 1) ** (j - 1) * UNIT
    rhs = j**j * mu * U
    for part in range(n):
        duration = knots[part + 1][0] - knots[part][0]
        require(duration > 0, "time order")
        slopes = []
        for i in (2 * part, 2 * part + 1):
            delta = [b - a for a, b in zip(ords[i], ords[i + 1])]
            require(min(delta) >= 0, "time monotonicity")
            slopes.append(delta)
            if previous is not None:
                old, den = previous
                gain = max(0, max(x * den - y * duration for x, y in zip(delta, old)))
                variation += F(gain * T, den * duration * R * U)
            previous = delta, duration
        for k, col in [(l, 3), (u, 4)]:
            left = [
                remainder(t, dx, knots[part][col])
                for t in curves[2 * part : 2 * part + 3]
            ]
            right = [
                remainder(t, dx, knots[part + 1][col])
                for t in curves[2 * part : 2 * part + 3]
            ]
            for h in range(4):
                for idx, (a, b) in enumerate(
                    zip(left[min(2, h)], right[max(0, h - 1)])
                ):
                    testcount += 1
                    q = ceiling(U * amp * k * ((3 - h) * a + h * b), common)
                    if q <= 0:
                        continue
                    active += 1
                    y = (
                        ((3 - h) * slopes[0][idx] + h * slopes[1][idx])
                        * T
                        // (3 * duration * R)
                    )
                    require(
                        lhs * q**j <= rhs * y ** (j - 1), ("power", part, k, h, idx)
                    )
    a = profiles[-1]
    entry = F(a[J - 1] + 6 * a[J] + a[J + 1], 8 * R * U)
    g = lower(F(M, M + u))
    inv = lower(F(1, u))
    d = (lower(F(u)) + F(1, V)) / M
    e = g * inv
    base = g * (
        F(15265, 100000)
        + e * F(1175, 10000)
        - F(15, 1000) * e * e
        - d * e / 10
        - F(103, 1000) * d * d
    )
    cost = F(mu, UNIT) * (1 - base * inv)
    cost *= F(M, l) ** j * F(prod(range(l, l + j)), prod(range(M - j + 1, M + 1)))
    margin = base - cost - entry - variation / M
    require(margin > F(1, 500), "insufficient margin")
    return l, u, n, testcount, active, margin


def main(folder):
    rows = []
    for i in range(30):
        a = verify(folder / ("solver%d.txt" % i))
        print(*a[:-1], int(10**9 * a[-1]), flush=True)
        require(a[0] == (rows[-1][1] + 1 if rows else 5), "gap in capacities")
        rows.append(a)
    require(rows[-1][1] == 4449, "last capacity")
    print("Slabs", sum(t[2] for t in rows))
    print("Coefficients (including repeated endpoints)", sum(t[3] for t in rows))
    print("Positive tests", sum(t[4] for t in rows))
    print(
        "Minimum margin times one billion, rounded down",
        int(10**9 * min(t[-1] for t in rows)),
    )


if __name__ == "__main__":
    main(
        Path(sys.argv[1])
        if len(sys.argv) > 1
        else Path(__file__).resolve().parent / "data"
    )
