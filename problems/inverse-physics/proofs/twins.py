"""Rigorous finite-angle collision and separating measurement.

Only Python integers and rational numbers enter the checks. Source strengths
are trial coefficients, not trusted PDE solutions. See paper/map-twin.tex.
Run python3 -B proofs/twins.py from the project root.
"""

import json
import sys
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, isqrt
from pathlib import Path

from equator import GAMMA as E_GAMMA
from equator import PI as E_PI
from equator import P as E_P

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

# Endpoints are scaled by S.
BITS = 148
S = 1 << BITS
ONE = (S, S)
ZERO = (0, 0)
UNIT = (ONE, ZERO)
K = F(7, 2)
N = 640
EPS = F(1, 10**10)
INITIAL = (20, 75, 145, 235)
CERT = Path(__file__).with_name("twins-input.json")


def up(a, b):
    return -((-a) // b)


def num(x):
    t = F(x) * S
    return t.numerator // t.denominator, up(t.numerator, t.denominator)


def convert(p):
    return p.a * S // E_P, up(p.b * S, E_P)


PI = convert(E_PI)
GAMMA = convert(E_GAMMA)


def neg(a):
    return -a[1], -a[0]


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[1], a[1] - b[0]


def mul(a, b):
    p, q = a
    u, v = b
    lo, hi = min(p * u, p * v, q * u, q * v), max(p * u, p * v, q * u, q * v)
    return lo >> BITS, -((-hi) >> BITS)


def scale(x, a, b=1):
    assert b > 0
    if a < 0:
        return neg(scale(x, -a, b))
    return x[0] * a // b, up(x[1] * a, b)


def inv(a):
    assert 0 < a[0] <= a[1]
    return (S * S) // a[1], up(S * S, a[0])


def root(a):
    assert 0 <= a[0] <= a[1]
    return isqrt(a[0] * S), isqrt(a[1] * S) + 1


def plus(z, w):
    return add(z[0], w[0]), add(z[1], w[1])


def minus(z, w):
    return sub(z[0], w[0]), sub(z[1], w[1])


def times(z, w):
    return sub(mul(z[0], w[0]), mul(z[1], w[1])), add(mul(z[0], w[1]), mul(z[1], w[0]))


def amplify(z, a):
    return mul(z[0], a), mul(z[1], a)


def rotate(z):
    return neg(z[1]), z[0]


def dot(z, w):
    return add(mul(z[0], w[0]), mul(z[1], w[1]))


def mag(x):
    return max(abs(x[0]), abs(x[1]))


def norm(z):
    return isqrt(mag(z[0]) ** 2 + mag(z[1]) ** 2) + 1


def low(z):
    def a(x):
        return max(0, x[0], -x[1])

    return isqrt(a(z[0]) ** 2 + a(z[1]) ** 2)


def horner(row, t):
    # Coefficients in descending degree. Use only positive arguments.
    u, v = t
    assert 0 <= u <= v <= S
    a = b = 0
    for l, h in row:
        a = l + ((a * (u if a >= 0 else v)) >> BITS)
        b = h - (((-b) * (v if b >= 0 else u)) >> BITS)
    return a - TAIL, b + TAIL


def table(seq, div=1):
    return [num(z * F(1, div)) for z in reversed(list(seq))]


TAIL = up(S, 10**32)
SIN = table(F((-64) ** j, factorial(2 * j + 1)) for j in range(40))
COS = table(F((-64) ** j, factorial(2 * j)) for j in range(40))
assert 2 * 8**81 * 10**32 < factorial(80)
ATANH = table(F(2, 2 * j + 1) for j in range(40))
assert 3 * 10**32 < 3**80
J = [F((-32) ** j, factorial(j) ** 2) for j in range(48)]
H = [v * sum(F(1, t) for t in range(1, j + 1)) for j, v in enumerate(J)]
assert 2 * 48**2 * 32**48 * 10**32 < factorial(48) ** 2
J0 = table(J)
JX = table((j * J[j] for j in range(1, len(J))), 32)
HS = table(H)
HX = table((j * H[j] for j in range(1, len(H))), 32)


def logunit(x):
    assert 0 <= x[0] <= x[1] <= up(S, 3)
    return mul(x, horner(ATANH, mul(x, x)))


LOG2 = logunit(num(F(1, 3)))


def log_single(x):
    assert x > 0
    j = x.bit_length() - 1 - BITS
    den = 1 << (BITS + j)
    t = (x - den) * S
    return add(scale(LOG2, j), logunit((t // (x + den), up(t, x + den))))


def logval(q):
    # One reduction usually suffices. One extra bit of enclosure
    # permits using two reductions if a dyadic breakpoint is straddled.
    x, y = q
    assert x > 0
    if x.bit_length() != y.bit_length():
        return log_single(x)[0], log_single(y)[1]
    j = x.bit_length() - 1 - BITS
    den = 1 << (BITS + j)
    return add(scale(LOG2, j), logunit(((x - den) * S // (x + den), up((y - den) * S, y + den))))


def trig(t):
    assert mag(t) <= 8 * S
    sq = mul(t, t)
    q = scale((max(0, sq[0]), sq[1]), 1, 64)
    return horner(COS, q), mul(t, horner(SIN, q))


@lru_cache(None)
def phase(i, n):
    return trig(scale(PI, 2 * (i % n), n))


RE_FACTOR = neg(scale(inv(PI), 1, 2))
FAR = inv(root(scale(PI, 56)))


def kernel(x, need_derivative):
    # x=(k*r/2)^2. Real part -Y0/4 and imaginary part J0/4.
    assert x[0] > 0 and x[1] <= 32 * S
    u = scale(x, 1, 32)
    L = add(scale(logval(x), 1, 2), GAMMA)
    a = horner(J0, u)
    b = horner(HS, u)
    G = (mul(RE_FACTOR, sub(mul(L, a), b)), scale(a, 1, 4))
    if not need_derivative:
        return G, None
    da = horner(JX, u)
    db = horner(HX, u)
    e = add(sub(mul(L, da), db), scale(mul(inv(x), a), 1, 2))
    return G, (mul(RE_FACTOR, e), scale(da, 1, 4))


def wall(params, i, n, radius=F(1)):
    v = (params[0], params[1])
    v = plus(v, amplify(phase(i, n), mul(params[2], num(radius))))
    q = F(1)
    for j in range(3, len(params), 2):
        q /= radius
        mode = phase((-(j // 2) * i) % n, n)
        v = plus(v, amplify(times(mode, (params[j], params[j + 1])), num(q)))
    return v


def pair(row):
    return num(row[0]), num(row[1])


def geometry(parameters, delta, rho):
    """The triangle bounds are for the full coefficient box."""
    amps = [F(norm((parameters[j], parameters[j + 1])), S) for j in range(3, len(parameters), 2)]
    a = F(parameters[2][0], S)
    b = F(parameters[2][1], S)
    center = F(norm((parameters[0], parameters[1])), S)
    assert F(79, 100) < a <= b < F(84, 100)
    assert F(7, 10) <= rho <= F(74, 100)
    assert sum(j * v / rho ** (j + 1) for j, v in enumerate(amps, 1)) < F(11, 20) * a
    assert center + rho * b + sum(v / rho**j for j, v in enumerate(amps, 1)) < 1
    assert center + b * F(129, 100) + sum(v * F(129, 100) ** j for j, v in enumerate(amps, 1)) < F(
        3, 2
    )
    bound = F(sum(mag(v) for row in delta for v in row), S)
    assert bound < 20
    r = bound * EPS
    assert 6 >= len(amps)
    assert (F(129, 100) ** 6) * bound < 100
    # At any parameter variation, the sum of coefficient movements is <=r.
    p = center + sum(amps) + r
    d = sum(j * v for j, v in enumerate(amps, 1)) + 6 * r
    assert sum(j * (j + 2) * v for j, v in enumerate(amps, 1)) + 48 * r < a - r
    assert b + r + p < F(11, 10) and (b + r + d) * F(44, 7) < 7
    assert (a - r) * (a - r - d) / (b + r + d) - p > F(3, 10)
    assert a * (1 - rho) * F(9, 20) - r > F(2, 25)
    return r


def setup(rec, is_disk):
    par = list(map(num, rec["parameters"]))
    rho = F(rec["source_radius"])
    raw = rec["shifts"]
    assert len(raw) == len(par)
    assert all(len(row) == (0 if is_disk else 8) for row in raw)
    delta = [list(map(num, t)) for t in zip(*raw)]
    change = geometry(par, delta, rho)
    if is_disk:
        assert list(map(F, rec["parameters"])) == [0, 0, F(4, 5)]
    else:
        assert F(low(wall(par, 1, 360)), S) - change > F(988, 1000)
    n = len(rec["strengths"])
    assert n > 0 and all(len(row) == 1 + len(delta) for row in rec["strengths"])
    sources = [wall(par, i, n, rho) for i in range(n)]
    coeffs = [list(map(pair, row)) for row in rec["strengths"]]
    assert sum(norm(row[0]) for row in coeffs) < 32 * S
    assert sum(norm(c) for row in coeffs for c in row[1:]) < 7000 * S
    return par, delta, sources, coeffs


def residual(model):
    par, delta, sources, coeffs = model
    r0 = r1 = 0
    for i in range(N):
        z = wall(par, i, N)
        plane = trig(scale(z[0], 7, 2))
        val = plane
        grad_x = amplify(rotate(plane), num(K))
        grad_y = (ZERO, ZERO)
        slopes = [(ZERO, ZERO)] * len(delta)
        for y, c in zip(sources, coeffs, strict=True):
            u = minus(z, y)
            X = scale(dot(u, u), 49, 16)
            g, dg = kernel(X, bool(delta))
            val = plus(val, times(g, c[0]))
            if delta:
                grad = times(dg, c[0])
                grad_x = plus(grad_x, amplify(grad, scale(u[0], 49, 8)))
                grad_y = plus(grad_y, amplify(grad, scale(u[1], 49, 8)))
                for j, cm in enumerate(c[1:]):
                    slopes[j] = plus(slopes[j], times(g, cm))
        mass = 0
        for cm, h in zip(slopes, delta, strict=True):
            v = wall(h, i, N)
            mass += norm(plus(cm, plus(amplify(grad_x, v[0]), amplify(grad_y, v[1]))))
        r0 = max(r0, norm(val))
        r1 = max(r1, mass)
    return F(r0, S), F(r1, S)


def far(model, angle, *, linear=False):
    _, delta, sources, coeffs = model
    p = phase(angle, 360)
    out = [(ZERO, ZERO)] * (len(delta) + 1 if linear else 1)
    for y, c in zip(sources, coeffs, strict=True):
        u = trig(scale(dot(p, y), -7, 2))
        for j in range(len(out)):
            out[j] = plus(out[j], times(u, c[j]))
    return [times(z, (FAR, FAR)) for z in out]


def analytic_constants():
    # Check the bounds used in the proof of the interpolation and stability steps.
    assert F(1) + F(1, 4) + F(1, 32) + F(1, 384) * F(16, 15) < F(129, 100)
    assert F(74, 100) * F(129, 100) < F(96, 100)
    assert F(79, 100) * F(4, 100) * F(3, 10) > F(9, 1000)
    assert F(1, 10**4) < F(49, 16) * F(9, 1000) ** 2 and F(49, 16) * F(5, 2) ** 2 < 20
    assert sum(F(1, factorial(j)) for j in range(9)) + F(10, 9 * factorial(9)) < F(68, 25)
    assert F(68, 25) ** 9 < 10**4
    assert sum(F(10**i, factorial(i)) for i in range(17)) > 10**4
    # At kr=1/4, H1 = -d H0/d(kr).  G=i H0/4.
    g, d = kernel(num(F(1, 64)), True)
    assert norm(g) * 2 < S and norm(d) < 8 * S
    assert F(2, 25) * K > F(1, 4)
    assert K**2 / 2 + 4 / F(2, 25) < 60
    assert FAR[1] ** 2 * 2 * 100**2 < 11**2 * S * S
    assert F(11, 100) * 7 * (K + 2 * (F(1, 2) + 2 * K * F(11, 10)) / F(3, 10)) < 50
    # Bound on the residual and its first derivative columns on the complex strip.
    eta = F(1, 4)
    assert N % 2 == 0 and N >= 640
    assert sum(F(80**i, factorial(i)) for i in range(90)) > 10**34
    assert 4 * 10**14 * F(1, 10**34) * 5 < F(1, 10**18)
    assert 1 / (1 + eta) <= F(4, 5)
    assert N <= 26**2
    # Uniform quadratic remainder for radius EPS in the max norm.
    quadratic = (K * K * 20**2 + 32 * 60 * 20**2) / 2 + 7000 * 4 * 20
    assert quadratic < 10**6
    return quadratic


def read_data(path):
    with Path(path).open() as stream:
        data = json.load(stream)
    return setup(data["disk"], True), setup(data["rival"], False)


def ceilunits(x, m):
    t = x * m
    return up(t.numerator, t.denominator)


def run(path=CERT):
    quad = analytic_constants()
    disk, rival = read_data(path)
    e0, e1 = residual(disk)
    f0, f1 = residual(rival)
    assert e1 == 0 and max(e0, f0) < F(1, 10**14) and f1 < F(1, 10**8)

    def extend(x):
        return 26 * x + F(1, 10**18)

    err_disk = 50 * extend(e0)
    err_rival = 50 * (extend(f0) + 8 * EPS * extend(f1) + EPS**2 * quad)
    defect = mismatch = 0
    for j, degree in enumerate(INITIAL):
        v = far(rival, degree, linear=True)
        defect = max(defect, norm(minus(v[0], far(disk, degree)[0])))
        target = [(ONE if i == j else ZERO, ONE if i == j + 4 else ZERO) for i in range(8)]
        mismatch = max(mismatch, sum(norm(minus(x, t)) for x, t in zip(v[1:], target, strict=True)))
    assert F(defect, S) < F(1, 10**12)
    assert F(mismatch, S) < F(1, 10**6)
    total = F(defect, S) + F(mismatch, S) * EPS + err_disk + err_rival
    assert total < EPS
    # Bound the gap on ALL integer-degree directions, uniformly on the box.
    inc = err_disk + err_rival + F(11, 100) * 7000 * EPS
    assert inc < F(1, 10**7)
    lower = []
    upper = []
    for j in range(360):
        u = minus(far(rival, j)[0], far(disk, j)[0])
        lower.append(F(low(u), S) - inc)
        upper.append(F(norm(u), S) + inc)
    best = lower.index(max(lower))
    runner = max(upper[:best] + upper[best + 1 :])
    assert best == 338 and lower[best] > runner and lower[best] > F(53, 1000)
    return dict(
        k="7/2",
        initial_degrees=list(INITIAL),
        box_radius=str(EPS),
        samples=N,
        orders=[len(disk[2]), len(rival[2])],
        sample_max_upper_units_1e18=[ceilunits(t, 10**18) for t in (e0, f0, f1)],
        mismatch_upper_units_1e15=ceilunits(F(mismatch, S), 10**15),
        data_defect_upper_units_1e18=ceilunits(F(defect, S), 10**18),
        fixed_point_bound_upper_units_1e15=ceilunits(total, 10**15),
        wall_gap_lower="47/250",
        best_receiver=best,
        gap_lower_units_1e9=int(lower[best] * 10**9),
        gap_upper_units_1e9=ceilunits(upper[best], 10**9),
        all_other_gaps_upper_units_1e9=ceilunits(runner, 10**9),
    )


if __name__ == "__main__":
    print(json.dumps(run(*sys.argv[1:]), indent=2))
