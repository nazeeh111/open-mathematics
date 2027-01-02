"""Integer bounds for distinguishing two noncongruent analytic walls.

Uses only the standard library and the sibling interval modules.
A floating approximation to the scattering problem is never an input.
See paper/relative-check.tex. Run from the project root with
python3 -B proofs/relative.py.
"""

import json
from fractions import Fraction as F
from math import factorial, isqrt

from equator import I, P, up
from receivers import ceilmag, constants, minus, plus, times

if not __debug__:
    raise RuntimeError("proof assertions must be enabled")

K = 3
S = 10**69
G = 512


def quant(a):
    b = ((a.a + a.b) * S + P) // (2 * P)
    assert (b - 1) * P <= S * a.a <= S * a.b <= (b + 1) * P
    return b


def pair(v):
    return quant(v[0]), quant(v[1])


def bounds(N):
    rows, _ = constants(K, N, 1)
    assert sum(x.mag() for x in rows[-1][0]) * 10**72 < P
    return rows


def profile(m, side):
    """Radii 1 + (g - mean(g))/(1000 m) + side cos(m phi)/(100 m**3)."""
    assert type(m) is int and m >= 20 and side in (-1, 1)
    D = 8000 * m**3
    q = m * m
    return D, {
        2: (-2 * q, 0),
        -2: (-2 * q, 0),
        3: (q, q),
        -3: (q, -q),
        m: (40 * side, 0),
        -m: (40 * side, 0),
    }


def frame(m, side):
    """Moments divided by 2 pi. The complex coordinate x+iy is z."""
    D, z = profile(m, side)
    z[0] = D, 0
    powers = [{0: (1, 0)}]
    for _ in range(5):
        out = {}
        for a, x in z.items():
            for b, y in powers[-1].items():
                out[a + b] = plus(out.get(a + b, (0, 0)), times(x, y))
        powers.append(out)

    def moment(a, b):
        p = a + b + 2
        return tuple(F(x, p * D**p) for x in powers[p].get(b - a, (0, 0)))

    result = tuple(moment(a, b) for a in range(4) for b in range(4 - a))
    volume = moment(0, 0)[0]

    def avg(a, b):
        return tuple(t / volume for t in moment(a, b))

    def bar(a):
        return a[0], -a[1]

    c = avg(1, 0)
    e = avg(2, 0)
    norm = times(c, bar(c))[0]
    # a=E[(z-c)^2], v=E[(z-c)^2 (bar z - bar c)]
    a = minus(e, times(c, c))
    v = minus(minus(avg(2, 1), times(bar(c), e)), tuple(2 * x * (avg(1, 1)[0] - norm) for x in c))
    assert times(a, times(bar(v), bar(v)))[1] != 0
    return result


def wall_product(a, b, D, m):
    n = len(a)
    u = [0] * (n + 2 * m)
    v = [0] * (n + 2 * m)
    for j, (c, d) in b.items():
        if d:
            for i, (x, y) in enumerate(a, j + m):
                u[i] += x * c - y * d
                v[i] += y * c + x * d
        else:
            for i, (x, y) in enumerate(a, j + m):
                u[i] += x * c
                v[i] += y * c
    return [(x // D, y // D) for x, y in zip(u, v, strict=True)]


def residual(f, g, D, wall, m, J, N):
    """Horner evaluation in r-1. No circular convolution."""
    real, imag = zip(*f, strict=True)
    dr, di = zip(*g, strict=True)
    u = [real, dr]
    v = [imag, di]
    modesq = [i * i for i in range(-N, N + 1)]
    for j in range(J - 1):
        a = -(2 * j + 1)
        b = j * j + K * K
        c = -2 * K * K * j
        d = -K * K * j * (j - 1)
        for part in (u, v):
            values = [
                a * x + (n - b) * y + c * z + d * t
                for n, x, y, z, t in zip(
                    modesq,
                    part[j + 1],
                    part[j],
                    part[max(0, j - 1)],
                    part[max(0, j - 2)],
                    strict=True,
                )
            ]
            part.append(values)
    out = []
    for j in range(J, -1, -1):
        if out:
            out = wall_product(out, wall, D, m)
        else:
            out = [(0, 0)] * (2 * N + 1)
        h = (J - j) * m
        den = factorial(j)
        for i, (x, y) in enumerate(zip(u[j], v[j], strict=True), h):
            p, q = out[i]
            out[i] = p + x // den, q + y // den
    return out


def mode_data(rows, N):
    centers = [(pair(d), pair(b)) for d, b, _ in rows]
    return [centers[abs(j)] for j in range(-N, N + 1)]


def solve(side, m, N, J, steps, rows, centers, verbose=False):
    D, wall = profile(m, side)
    H = [sum(ceilmag(*v) * abs(i) ** j for i, v in wall.items()) for j in range(3)]
    assert 1000 * H[0] < D and 100 * H[1] < D and 10 * H[2] < D
    f = [(0, 0)] * (2 * N + 1)
    for iteration in range(steps):
        g = []
        for w, (d, b) in zip(f, centers, strict=True):
            x, y = times(b, w)
            g.append((d[0] + x // S, d[1] + y // S))
        out = residual(f, g, D, wall, m, J, N)
        f = [minus(a, b) for a, b in zip(f, out[J * m : J * m + 2 * N + 1], strict=True)]
        if verbose:
            print(side, m, iteration, sum(ceilmag(*a) for a in out), flush=True)
    # Certify only the final trial, with interval-derived data.
    g = []
    size = 0
    far = []
    for l, (x, y) in enumerate(f, -N):
        a = (I.rational(x, S), I.rational(y, S))
        d, b, c = rows[abs(l)]
        g.append(pair(plus(d, times(b, a))))
        size += ceilmag(x, y) + up(ceilmag(*g[-1]) + 2, K + abs(l) + 2)
        far.append(pair(times(c, a)))
    out = residual(f, g, D, wall, m, J, N)
    q = F(64 * H[0], D)
    E = 3 ** up(K + N + 2, 32)
    tail = F(E * size, S) * q ** (J + 1) / (1 - q)
    init = F(2 * (2 * N + 1) * 3 ** up(2 * (K + N + 2) * H[0], D), S)
    omitted = F(1000, 10**72)
    defect = F(sum(ceilmag(*v) for v in out) + 10 * len(out), S)
    err = 130 * (tail + init + omitted + defect) + F(2 * (2 * N + 1), S)
    if verbose:
        print(
            "tail, init, defect, total", *[float(x) for x in (tail, init, defect, err)], flush=True
        )
    return far, err


def angle_bounds(delta, N):
    """Piecewise linear interpolation in angle on a rational circle net."""
    bend = sum((i - N) ** 2 * ceilmag(*v) for i, v in enumerate(delta))
    assert sum(ceilmag(*v) for v in delta) < S
    # Skip zero coefficients at either end. Each table value uses both signs.
    last = max(abs(i - N) for i, v in enumerate(delta) if v != (0, 0))
    ans2 = 0
    best = None
    for j in range(G):
        a = G * G - j * j
        b = 2 * G * j
        c = G * G + j * j
        for r, s in ((a, b), (-b, a), (-a, -b), (b, -a)):
            u, v = S, 0
            x, y = delta[N]
            for i in range(1, last + 1):
                u, v = (r * u - s * v) // c, (s * u + r * v) // c
                l, h = delta[N + i]
                p, q = delta[N - i]
                x += (u * (l + p) - v * (h - q)) // S
                y += (u * (h + q) + v * (l - p)) // S
            t = x * x + y * y
            if t > ans2:
                ans2 = t
                best = [r, s, c]
    correction = 5 * N + 2
    return isqrt(ans2) - correction, isqrt(ans2) + 1 + correction + up(bend, 2 * G * G), best


def test(m, N, J, steps, verbose=False):
    assert N >= m and N <= 640
    assert frame(m, 1) == frame(m, -1)
    rows = bounds(N)
    centers = mode_data(rows, N)
    a, ea = solve(1, m, N, J, steps, rows, centers, verbose)
    b, eb = solve(-1, m, N, J, steps, rows, centers, verbose)
    delta = [minus(p, q) for p, q in zip(a, b, strict=True)]
    error = ea + eb
    e = up(S * error.numerator, error.denominator)
    lo, hi, direction = angle_bounds(delta, N)
    if verbose:
        print("gap/error", lo, hi, e, flush=True)
    assert lo > e and 100 * (hi + e) < 101 * (lo - e)
    return dict(
        order=m,
        N=N,
        degree=J,
        iterations=steps,
        gap_min=lo - e,
        gap_max=hi + e,
        error_ticks=e,
        receiver=direction,
        radial_gap=str(F(1, 50 * m**3)),
    )


CASES = (
    (20, 130, 13, 10),
    (28, 190, 15, 11),
    (36, 248, 18, 14),
    (44, 432, 24, 19),
    (52, 536, 26, 22),
    (60, 638, 26, 22),
)


if __name__ == "__main__":
    import sys

    records = []
    for problem in CASES:
        row = test(*problem)
        if "--details" in sys.argv:
            print(row, file=sys.stderr, flush=True)
        records.append(row)
    print(json.dumps(dict(scale=S, k=K, samples=records), indent=2))
