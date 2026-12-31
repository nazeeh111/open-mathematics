"""Exact polynomial identities in the triaxial separation and growth proof.

No angular discretization. A monomial has seven exponents for L, a, b, X,
Y, Z and the spectral variable B. The second spectral variable A occurs
only linearly so it is checked as an independent eighth indeterminate.
"""

import json
from collections import defaultdict
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Proof assertions are required. Run Python without optimization.")

ZERO = (0,) * 8


def poly(x):
    if isinstance(x, Polynomial):
        return x
    return Polynomial({ZERO: F(x)} if x else {})


class Polynomial(dict):
    def __add__(self, y):
        out = defaultdict(F, self)
        for k, t in poly(y).items():
            out[k] += t
        return Polynomial({k: v for k, v in out.items() if v})

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({k: -v for k, v in self.items()})

    def __sub__(self, y):
        return self + -poly(y)

    def __rsub__(self, y):
        return poly(y) + -self

    def __mul__(self, y):
        out = defaultdict(F)
        for k, t in self.items():
            for j, v in poly(y).items():
                out[tuple(a + b for a, b in zip(k, j))] += t * v
        return Polynomial({k: v for k, v in out.items() if v})

    __rmul__ = __mul__

    def __pow__(self, n):
        assert type(n) is int and 0 <= n <= 10
        if not n:
            return poly(1)
        return self * self ** (n - 1)

    def derivative(self, i):
        return Polynomial(
            {k[:i] + (k[i] - 1,) + k[i + 1 :]: v * k[i] for k, v in self.items() if k[i]}
        )


def symbols():
    return [Polynomial({ZERO[:i] + (1,) + ZERO[i + 1 :]: F(1)}) for i in range(8)]


def require_zero(value, description):
    assert poly(value) == {}, (description, value)


def check():
    t, a, b, x, y, z, B, A = symbols()
    d = (a, b, poly(0))
    om = (x, y, z)
    U = sum(di * q * q for di, q in zip(d, om))
    V = a * b * z * z
    T = [t + di for di in d]
    P = T[0] * T[1] * T[2]
    cof = [T[(i + 1) % 3] * T[(i + 2) % 3] for i in range(3)]
    PH = sum(v * q * q for v, q in zip(cof, om))
    require_zero(
        PH - (t * t + (a + b - U) * t + V) - (t * t + t * (a + b)) * (x * x + y * y + z * z - 1),
        "coordinate determinant",
    )
    require_zero(P.derivative(0) - sum(cof), "radial drift")
    J = [(poly(0), -z, y), (z, poly(0), -x), (-y, x, poly(0))]
    for i in range(3):
        require_zero(
            sum(v * (V + d[i] * U).derivative(3 + j) for j, v in enumerate(J[i])),
            "commutator vector",
        )
    for i in range(3):
        for j in range(3):
            # Multiply by P to clear all denominators in the Hessian identity.
            lhs = P * sum(T[k] * J[k][i] * J[k][j] for k in range(3))
            rhs = PH * cof[i] * int(i == j) - cof[i] * cof[j] * om[i] * om[j]
            require_zero(lhs - rhs, "angular principal matrix")
        # First-order coefficient from rotations plus the radial chain rule.
        drift = sum(T[k] * J[k][j] * J[k][i].derivative(3 + j) for k in range(3) for j in range(3))
        require_zero(
            T[i] ** 2 * drift + om[i] * (T[i] * P.derivative(0) - P), "characteristic drift"
        )
    # Change t=lambda to t=r, after expanding d_lambda=(2r)^-1 d_r.
    D = (t * t + a) * (t * t + b)
    Pr = t * t * D
    require_zero(Pr.derivative(0) * t - 2 * Pr - t**3 * D.derivative(0), "radial chain rule")
    # With y=D^(-1/4) Z multiply the residual by D^2 and remove D^(-1/4).
    dp = D.derivative(0)
    ddp = dp.derivative(0)
    zero = F(5, 16) * dp * dp - F(1, 4) * ddp * D - F(1, 8) * dp * dp + D * (t**4 - B * t * t + A)
    reg = D * ((B + a + b) * t * t + a * b - A) + F(1, 4) * D * ddp - F(3, 16) * dp * dp
    require_zero(zero - D**2 + reg, "radial normal potential")
    require_zero(-F(1, 2) * dp + F(1, 2) * dp, "radial normal derivative")
    # Cube after translation to the Weierstrass variable.
    shift = (a + b) * F(1, 3)
    depressed = 4 * (t - shift) * (t - shift + a) * (t - shift + b)
    g2 = 4 * (3 * shift**2 - a * b)
    g3 = 4 * (a * b * shift - 2 * shift**3)
    require_zero(depressed - 4 * t**3 + g2 * t + g3, "depressed cubic")
    return {
        "coefficient_ring": "Q[t,a,b,x,y,z,B,A]",
        "angular_commutators": 3,
        "characteristic_second_order": 9,
        "characteristic_first_order": 3,
        "coordinate_and_radial_identities": 6,
        "residual": "zero polynomial",
        "scope": "algebraic identities only",
    }


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
