"""Exact normalization and interpolation checks for finite receiver jets.

No Bessel-function values or complex analytic limits are inferred from
these checks. They independently compare two algebraic forms of the
coefficients in the disk and ball proofs, and exercise repeated nodes.
"""

import json
from fractions import Fraction as F
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("run without -O")


def beta(q, j):
    # Integral of y^(q-1) (1-y)^(j-1)/(j-1)! by finite binomial expansion.
    return sum((-1) ** i * comb(j - 1, i) / (q + i) for i in range(j)) / factorial(j - 1)


def beta_check():
    count = 0
    for n in range(1, 27):
        for shift in (F(0), F(1, 2)):
            for j in range(1, n + 1):
                q = n + shift - j
                if q > 0:
                    assert beta(q, j) == 1 / prod(q + i for i in range(j))
                    count += 1
        for j in range(1, n // 2 + 1):
            r = n - 2 * j
            q = r + j + F(1, 2)
            assert beta(q, j) == 1 / prod(n - F(1, 2) - i for i in range(j))
            count += 1
    return count


def legendre():
    # Bonnet recursion, then comparison to the coefficient after collecting
    # like powers of x. Cancel the common factor s^(2j) and 1/b_n.
    prev, p = {}, {0: F(1)}
    count = 0
    for n in range(49):
        odd = prod(range(1, 2 * n, 2))
        assert sum(p.values()) == 1
        for j in range(n // 2 + 1):
            r = n - 2 * j
            direct = F(2 * n + 1, 2) * (-1) ** j * p[r] * factorial(r) / odd
            ratio = prod(n - F(1, 2) - i for i in range(j))
            claimed = F(2 * n + 1, 2) / (4**j * factorial(j) * ratio)
            assert direct == claimed
            count += 1
        next_p = {
            r: F((2 * n + 1) * p.get(r - 1, 0) - n * prev.get(r, 0), n + 1)
            for r in range(n + 1, -1, -2)
        }
        prev, p = p, next_p
    return count


def simplex(moment, nodes):
    # Integrate the moment of a linear functional to this power over a
    # barycentric simplex. The multinomial factorials cancel. The coefficient
    # of z^moment in product (1-node*z)^-1 is computed by recurrence.
    h = [F(1)] + [F(0)] * moment
    for v in nodes:
        for i in range(1, len(h)):
            h[i] += v * h[i - 1]
    return h[-1] * factorial(moment) / factorial(moment + len(nodes) - 1)


def kergin():
    # Powers of linear forms reduce the simplex formula to one variable.
    # Verify the jet of the polynomial obtained by integrating derivatives,
    # including coincident, reordered and partly coincident projections.
    x, y, z = F(1, 3), F(-4, 7), F(7, 5)
    checks = 0
    for nodes in ((x,), (x, x), (x, y, x, z, x), (x, z, y, z, x, y), (y,) * 7, (x, 0, z, 0, y, y)):
        for m in range(22):
            coeff = [F(0)] * len(nodes)
            factor = [F(1)]
            for j, node in enumerate(nodes):
                if m < j:
                    break
                scalar = F(factorial(m), factorial(m - j)) * simplex(m - j, nodes[: j + 1])
                for k, weight in enumerate(factor):
                    coeff[k] += scalar * weight
                factor = [a - node * b for a, b in zip([0] + factor, factor + [0], strict=True)]
            for node in set(nodes):
                for d in range(nodes.count(node)):
                    got = sum(
                        c * comb(k, d) * node ** (k - d) for k, c in enumerate(coeff) if k >= d
                    )
                    assert got == (comb(m, d) * node ** (m - d) if m >= d else 0)
                    checks += 1
    return checks


if __name__ == "__main__":
    print(
        json.dumps(
            dict(
                beta_identities=beta_check(),
                legendre_coefficients=legendre(),
                simplex_jet_values=kergin(),
            ),
            indent=2,
        )
    )
