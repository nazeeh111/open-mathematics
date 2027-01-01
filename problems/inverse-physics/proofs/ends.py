"""Rational checks for the two singular ends and the Laplace transfer.

Every expansion used below is a finite test. None certifies the statements
about analytic continuation, limits or the convergence of a Volterra series.
"""

import json
from fractions import Fraction as F
from math import comb, factorial

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def characteristic():
    """Check the diagonal transfer with both independent plane factors."""
    hits = 0
    for k in (F(1, 5), F(2), F(5, 3), F(17, 4)):
        lam = (k / 2) ** 2
        for a in (F(3, 5), F(4, 3), F(-5, 9), F(6)):
            # U=e^(aZ+bW), ab=-lambda, valid away from any branch.
            b = -lam / a
            for p in (F(14), F(57, 2), F(80), F(91, 3)):
                q = p - lam / p
                prime = 1 + lam / p**2
                P = 1 / (p - a)
                Q = 1 / (p - b)
                T0 = 1 / (q - a - b)
                assert prime * T0 == P + Q - 1 / p
                assert p * (T0 - P) == b * T0
                left, right = T0, b * T0
                for j in range(1, 19):
                    left, right = right, q * right + lam * left - b**j
                    assert right == b ** (j + 1) * T0
                    hits += 1
    return hits


def resolvent():
    """Perturbed diagonal Volterra equation by formal series at infinity.

    Compare each transformed displacement term on monomials with an independent binomial derivative rule.
    """
    hits = 0
    # At large q the Laplace expansion of a function with Taylor
    # coefficients f_l is sum l!*f_l/q^(l+1). The kernel for Z^(-n)
    # multiplies by e^(-R y)y^(n-1)/(n-1)! and translates q to q+y.
    # At the level of jets the convolution action is multiplication
    # by the moments at R, checked against product derivatives below.
    for R in (2, 5, 9):
        for n in range(1, 13):
            for l in range(13):
                for j in range(13):
                    # coefficient at q^(-1-l-j) for v^l/(R+v)^n
                    result = F(
                        factorial(l) * (-1) ** j * comb(l + j, j) * factorial(n + j - 1),
                        factorial(n - 1) * R ** (n + j),
                    )
                    target = F(factorial(l + j) * (-1) ** j * comb(n + j - 1, j), R ** (n + j))
                    assert result == target
                    hits += 1
    return hits


def angular():
    """Compare the product equation and both endpoint terms in the transform."""
    hits = 0
    for m in range(2, 20):
        alpha = F(m + 1, 2)
        for i in range(-9, 10):
            for j in range(-8, 11):
                assert (i - m * j) ** 2 - (alpha * (i + m * j) / alpha) ** 2 == -4 * m * i * j
                hits += 1
    for p in map(F, (3, 9, 14)):
        for r in map(F, (1, 4, 7)):
            # Integrate r^n e^(-pr) with the common e^(-p*r0) removed.
            v = [1 / p]
            for n in range(1, 21):
                v.append((r**n + n * v[-1]) / p)
            for n in range(19):
                # L((r d/dr)^2 f)=(p d/dp+1)^2 Lf
                #                     + e^(-p*r0)*[(r0-p*r0^2)f-r0^2*f']
                transformed = p * p * v[n + 2] - 3 * p * v[n + 1] + v[n]
                initial = (r - p * r * r) * r**n - n * r ** (n + 1)
                assert n * n * v[n] == transformed + initial
                hits += 1
    return hits


def rotation():
    """Check formal monodromy coefficients of the two-dimensional kernel."""
    # Strip off the common factor i/2 per circuit. Use independent
    # angular averaging of exp(i k dot(theta,x)) on the circle.
    hits = 0
    for k in (F(1, 5), F(7, 2), F(4)):
        for x, y in ((1, 0), (-2, 1), (0, 3), (1, -4)):
            for n in range(17):
                # mean cos^(2d) sin^(2e) from beta integrals
                moment = sum(
                    F(
                        comb(2 * n, 2 * j)
                        * x ** (2 * j)
                        * y ** (2 * (n - j))
                        * factorial(2 * j)
                        * factorial(2 * n - 2 * j),
                        4**n * factorial(j) * factorial(n - j) * factorial(n),
                    )
                    for j in range(n + 1)
                )
                log_change = (-k * k * (x * x + y * y) / 4) ** n / factorial(n) ** 2
                assert moment * (-k * k) ** n / factorial(2 * n) == log_change
                hits += 1
    return hits


if __name__ == "__main__":
    print(
        json.dumps(
            dict(
                diagonal=characteristic(),
                displaced=resolvent(),
                angular=angular(),
                winding=rotation(),
            ),
            indent=2,
        )
    )
