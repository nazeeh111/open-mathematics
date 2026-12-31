"""Integer proof of the interior barrier inequalities for nonradial stability."""

import json
from fractions import Fraction as F
from math import comb, factorial

from equator import ONE, STEP, ZERO, I, P, starts

if not __debug__:
    raise RuntimeError("Proof assertions are required. Run Python without optimization.")


def addscaled(p, q, a=ONE, b=ONE):
    n = max(len(p), len(q))
    return [a * u + b * v for u, v in zip(p + [ZERO] * (n - len(p)), q + [ZERO] * (n - len(q)))]


def bern(p):
    # Input polynomial in t in [-1,1]. First substitute t=2x-1.
    n = len(p) - 1
    b = [
        sum((p[j].scale((-1) ** (j - k) * 2**k * comb(j, k)) for j in range(k, n + 1)), ZERO)
        for k in range(n + 1)
    ]
    return [
        sum((b[j].scale(comb(k, j), comb(n, j)) for j in range(k + 1)), ZERO) for k in range(n + 1)
    ]


def halves(row):
    left = [row[0]]
    right = [row[-1]]
    while len(row) > 1:
        row = [(a + b).scale(1, 2) for a, b in zip(row, row[1:])]
        left.append(row[0])
        right.append(row[-1])
    return left, right[::-1]


def exclude(x, y, depth=21):
    # At least one complex coordinate stays outside [-1/4,1/4].
    low = max(min(t.a for t in a) for a in (x, y, [-v for v in x], [-v for v in y]))
    if low > P // 4:
        return (low, 1)
    assert depth > 0
    a, b = [exclude(s, t, depth - 1) for s, t in zip(halves(x), halves(y))]
    return min(a[0], b[0]), a[1] + b[1]


def radial(d, x, n):
    h = list(starts(x)[d - 2])
    for l in range(1, n + 1):
        h.append(tuple(h[-1][j].scale((2 * l + d - 2) * STEP, x) - h[-2][j] for j in (0, 1)))
    return h


def check(d, R, r, n):
    ref = radial(d, R * STEP, n)
    h = radial(d, int(r * STEP), n)
    assert 0 < r < R and int(r * STEP) == r * STEP and r <= 2
    # Real radial solution times i^l*i/H_l(R).
    flux = ZERO
    x, y = [ZERO], [ZERO]
    z = [ONE]
    old = [ZERO]
    for l in range(n + 1):
        j, v = ref[l]
        a, b = h[l]
        den = j * j + v * v
        wr = v * a - j * b
        w = (1 if not l else 2) if d == 2 else 2 * l + 1
        c = (wr * v / den).scale(w)
        s = (wr * j / den).scale(w)
        for _ in range(l % 4):
            c, s = -s, c
        x = addscaled(x, z, ONE, c)
        y = addscaled(y, z, ONE, s)
        if d == 2:
            old, z = z, addscaled([ZERO] + z, old, I.rational(2 if l else 1), -ONE)
        else:
            old, z = (
                z,
                addscaled([ZERO] + z, old, I.rational(2 * l + 1, l + 1), I.rational(-l, l + 1)),
            )
        if l <= 14:
            # For each higher l the real radial factor and its outward
            # derivative have opposite signs, and the regular DN value is positive.
            assert a.a > 0
            jp = a.scale(l * r.denominator, r.numerator) - h[l + 1][0]
            vp = b.scale(l * r.denominator, r.numerator) - h[l + 1][1]
            derivative = v * jp - j * vp
            flux = flux + ((wr * (derivative - (jp / a) * wr)) / den).scale(w)
    assert R <= 14
    assert flux.b < -P
    q = n + 1
    # Uniform sum of all omitted angular terms; geometric ratio < 1/2.
    assert (2 * q + 3) * F(R**2, 2) / (r * (q + 1) * (2 * q + 1)) < F(1, 2)
    tail = (
        2
        * (2 * q + 1)
        * ((r / 2) ** q + F(R, r) ** (d - 2) * (R * R / (2 * r)) ** q)
        / factorial(q)
    )
    assert tail < F(1, 8)
    low, parts = exclude(bern(x), bern(y))
    return dict(
        dimension=d,
        size=R,
        radius=str(r),
        order=n,
        tail=float(tail),
        coordinate_lower=low / P,
        subintervals=parts,
        flux_upper=flux.b / P,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print(json.dumps([check(d, 5, F(3, 2), 44) for d in (2, 3)], indent=2))
