"""Integer enclosure of the directional pressure margins in paper/order.tex.

All decisive tests are interval or integer comparisons. Run without -O.
The associated power identity and maximum principles are proved separately.
"""

import json
from fractions import Fraction as F

from barrier import radial
from equator import ONE, STEP, ZERO, I, P, leading, pcoef, ration
from noisy_wave import root, times, trig

if not __debug__:
    raise RuntimeError("The proof requires assertions. Run Python without optimization.")

# Dimension, observable, scaled enclosing radius, outer sphere, phase, two dual weights.
ROWS = (
    (2, "amplitude", F(1, 64), F(5, 64), F(27, 100), F(7, 4), F(-9, 4)),
    (3, "amplitude", F(1, 16), F(13, 64), F(1, 20), F(11, 8), F(-2)),
    (2, "quadrature", F(3, 32), F(21, 64), F(8, 25), F(2, 3), F(-6, 5)),
    (3, "quadrature", F(11, 64), F(7, 16), F(1, 10), F(1, 2), F(-1)),
)
N = 12


def scaled(s):
    x = s * STEP
    assert x.denominator == 1 and 0 < x <= STEP // 2
    return int(x)


def enclosure(dim, x, t, mu):
    """Evaluate sum d_l T_l |H_l(t)|^q, q=0,1,2 with geometric tail."""
    assert dim in (2, 3) and 0 < x < t <= F(1, 2)
    center = radial(dim, scaled(x), N)
    ring = radial(dim, scaled(t), N)
    sums = [ZERO, ZERO, ZERO]
    for l in range(N + 1):
        j, y = center[l]
        z = ration(mu) * j - y
        assert j.a > 0 and y.b < 0 and z.a > 0
        if l == 0:
            z0 = z
            w0 = j / z
        if l == 1:
            assert z.a > z0.b
        d = (1 if l == 0 else 2) if dim == 2 else 2 * l + 1
        w = (j / z).scale(d)
        a, b = ring[l]
        mag2 = a * a + b * b
        mag = root(mag2)
        term = [w, w * mag, w * mag2]
        sums = [a + b for a, b in zip(sums, term)]
    ratio = (
        (1 + F(1, N))
        * (1 + t / (2 * N)) ** 2
        * (x / t) ** 2
        / ((1 - x / (2 * N)) * (1 - x * x / (4 * N)))
    )
    assert ratio <= F(1, 4)
    sums = [a + I(0, b.b).scale(1, 3) for a, b in zip(sums, term)]
    return w0, ring[0], sums


def row(dim, mode, x, t, phi, left, right):
    kappa = ONE + (root(ONE.scale(2)) if mode == "amplitude" else ZERO)
    norm = root(ONE + kappa * kappa)
    cp, sp = trig(ration(phi))
    ct, st = trig(ration(t))
    margins = []
    for sign, mu in ((-1, left), (1, right)):
        beta = times((cp, sp), (ONE, kappa.scale(sign)))
        assert beta[0].a > 0
        base = beta[0] * ct - I(0, beta[1].mag()) * st
        a0, h0, (s0, s1, s2) = enclosure(dim, x, t, mu)
        u, v = h0
        lo = times(times(beta, (ration(mu), ONE)), h0)[0] * a0
        err = norm * root(ONE + ration(mu * mu)) * (s1 - a0 * root(u * u + v * v) + root(s0 * s2))
        margin = base - (lo + err).scale(1, 2)
        margins.append((margin.a * 1000000) // P)
    _, (j, _), (s0, s1, s2) = enclosure(dim, x, t, F(0))
    upper = (ONE + (s1 + root(s0 * s2)).scale(1, 2)) / j
    return dict(
        dimension=dim,
        observable=mode,
        enclosing=str(x),
        test=str(t),
        phase=str(phi),
        multipliers=[str(left), str(right)],
        lower_millionths=margins,
        upper_millionths=-((-upper.b * 1000000) // P),
    )


def spherical_check(dim, radius, cosine):
    """Bounds on the normalized modulus in millionths."""
    x = radius * STEP
    assert x.denominator == 1 and F(1, 4) <= radius <= 6 and abs(cosine) <= 1
    n = 36
    table = radial(dim, int(x), n)
    a, b = ZERO, ZERO
    prev, z = ZERO, ONE
    for j in range(n + 1):
        p, q = table[j]
        mult = (1 if j == 0 else 2) if dim == 2 else 2 * j + 1
        factor = (z * p).scale(mult) / (p * p + q * q)
        a, b = a + factor * p, b - factor * q
        if dim == 2:
            prev, z = z, ration(cosine) * z.scale(1 if j == 0 else 2) - prev
        else:
            prev, z = z, (ration(cosine) * z.scale(2 * j + 1) - prev.scale(j)).scale(1, j + 1)
    first = n + 1
    mult = 2 if dim == 2 else 2 * first + 1
    lead = leading(dim, first)
    # Growth in multiplicities is included. Successive majorants shrink by at least two.
    assert 2 * radius**2 / (2 * first) ** 2 < F(1, 2)
    tail = ration(mult * 2 * pcoef(dim, first) * radius ** (2 * first + dim - 2)) / lead
    combined = root(a * a + b * b)
    return [((combined.a - tail.b) * 10**6) // P, -((-(combined.b + tail.b) * 10**6) // P)]


def reversal(dim, cosine, r1, r2):
    radii = [F(1, 4), r1, r2]
    bounds = [spherical_check(dim, v, cosine) for v in radii]
    assert bounds[0][1] < bounds[2][0] and bounds[2][1] < bounds[1][0]
    return dict(
        dimension=dim, cosine=str(cosine), radii=list(map(str, radii)), normalized_millionths=bounds
    )


def run():
    items = [row(*case) for case in ROWS]
    gains = [80, 110, 15, 37]
    for item, gain in zip(items, gains, strict=True):
        assert min(item["lower_millionths"]) >= 1000 * gain
        assert item["upper_millionths"] < 2000000
    return {
        "uniform_margins": items,
        "reversals": [reversal(2, F(3, 4), F(7, 4), F(3)), reversal(3, F(7, 8), F(4), F(6))],
        "scope": "The spherical values test one receiver magnitude, not the complete far field.",
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
