"""Rational margins for the two-height, unknown-geometry area example."""

import json
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Proof assertions are required. Run Python without optimization.")


def certificate():
    # Archimedean bounds on pi. All decimal strings are exact.
    lp, hp = F(314, 100), F(22, 7)
    n = 16384
    beta, d, eta, a = (F(x) for x in ("1.01", ".49", ".2", ".98"))
    assert a / d == 2 and beta > d + eta and eta > 0
    r, t = F(1, 10), F(1, 5)
    assert (1 + r**2, 2 * r) == (beta, eta)
    assert ((1 + t**2) / 2, t) == (beta - d, eta)
    c = [F(1)]
    for x in [r, r, t, t]:
        c = [p + x * q for p, q in zip(c + [0], [0] + c)]
    assert sum(c[1:]) < 1
    radius = a * beta * (beta - d) / d
    assert radius == F("1.0504")
    area = lp * (radius**2 - sum(x**2 / (1 + j * n) for j, x in enumerate(c)))
    assert area > F(".32")

    def bound(lo, combined_sup):
        return 8 * eta * combined_sup * (1 + 1 / lo) ** 2 / lp

    a_min = beta - d - eta
    assert a_min == F(".32") and bound(a_min, 2 * beta + eta) < 20
    assert F(20, n) < F(".002")

    def f(x):
        return x * (x - d) / (x + d)

    assert 2 * d**2 < (beta - eta + d) ** 2
    assert f(beta - eta) > F(".19") and f(beta + eta) < F(".52")
    assert bound(F(".19"), F("1.04")) < 24
    x = (beta + d) ** 2 - eta**2
    hi = F(1 + isqrt(x.numerator * 10**24 // x.denominator), 10**12)
    assert hi**2 >= x and hi > 0
    low_average = beta - 2 * d + 2 * d * d / hi
    assert low_average > f(beta)
    margin = 2 / hp * (1 / f(beta) - 1 / low_average)
    assert margin > F(".014") and margin - F(24, n) > F(".010")
    return {
        "first_n": n,
        "area_difference_lower": ".32",
        "first_all_masks_upper": str(F(20, n)),
        "second_full_mask_lower": str(F(".014") - F(24, n)),
        "noise_radius": ".001",
        "radius": str(radius),
        "derivative_coefficients": [str(v) for v in c],
    }


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=2))
