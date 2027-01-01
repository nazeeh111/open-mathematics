"""Exact power enclosures on a concentric transmission geometry.

Real even polynomials in r/rho times angular cosines. The forward calculation
uses interface matching and a convergent series in contrast. It does not
evaluate the surrogate dot product used to design the experiment.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from math import prod

from .bands import ALPHA, GAMMA, RHO, K

# A rigorous upper bound on alpha times the norm of the relative perturbation.
RATIO = ALPHA * 44000 / 2


def profile(x):
    x = tuple(map(F, x))
    if len(x) != 4 or sum(a * a for a in x) > 1:
        raise ValueError("four real coefficients of norm at most one required")
    terms = {}
    for j, weight in enumerate(x, 1):
        if not weight:
            continue
        c1 = 2 / (3 + RHO**2)
        cj = 2 / (3 + RHO ** (2 * j + 2))
        scale = 2 * weight * RHO ** (4 - j) / (c1 * cj)
        # P(t^2) from the residues of the rational moment formula.
        for b in range(1, 6):
            coef = (j + b) * prod(F(b + j + k, k) for k in range(1, 5))
            coef *= prod(F(j + k, k - b) for k in range(1, 6) if k != b)
            terms[j + 2 * (b - 1), j] = scale * coef
    return terms


def _step(h, field):
    """Solve the next Poisson transmission problem in exact arithmetic."""
    modes = {}
    flux = {}
    for (a, i), q in h.items():
        for (b, j), v in field.items():
            if b == 0 or not v:
                continue
            l = a + b
            for signed in (j + i, j - i):
                m = abs(signed)
                z = q * v / 2
                flux[m] = flux.get(m, F(0)) - b * z
                factor = b * l - j * signed
                if l == m:
                    if factor:
                        raise ArithmeticError("unexpected Poisson resonance")
                elif factor:
                    modes[l, m] = modes.get((l, m), F(0)) - factor * z / (2 * (l * l - m * m))
    boundary = {}
    derivative = {}
    for (l, m), v in modes.items():
        boundary[m] = boundary.get(m, F(0)) + v
        derivative[m] = derivative.get(m, F(0)) + l * v
    for m, t in flux.items():
        tr = boundary.get(m, F(0))
        d = derivative.get(m, F(0))
        if m == 0:
            if 2 * d != t:
                raise ArithmeticError("unbalanced radial flux")
            modes[0, 0] = -tr
        else:
            beta = m * (1 - RHO ** (2 * m)) / (1 + RHO ** (2 * m))
            modes[m, m] = (t - 2 * d - beta * tr) / (2 * m + beta)
    return {k: v for k, v in modes.items() if v}


def _read(field, m):
    boundary = sum(v for (l, j), v in field.items() if j == m)
    return -2 * RHO**m * boundary / (1 + RHO ** (2 * m))


@dataclass(frozen=True)
class PowerSeries:
    """Rows are Taylor contributions including the appropriate power of alpha."""

    terms: tuple

    @classmethod
    def for_world(cls, x, order=2):
        if type(order) is not int or not 1 <= order <= 8:
            raise ValueError("select an integer order in 1..8")
        h = profile(x)
        fields = [{(m, m): 2 * RHO**m / (m * (3 + RHO ** (2 * m)))} for m in range(1, 6)]
        out = []
        for j in range(1, order + 1):
            fields = [_step(h, f) for f in fields]
            mat = tuple(tuple(ALPHA**j * _read(col, m) for m in range(1, 6)) for col in fields)
            if not all(mat[i][k] == mat[k][i] for i in range(5) for k in range(i)):
                raise ArithmeticError("non-reciprocal transmission solve")
            out.append(mat)
        return cls(tuple(out))

    def contributions(self, weights):
        v = tuple(map(F, weights))
        if len(v) != 5 or sum(a * a for a in v) > 2:
            raise ValueError("five cosine weights with squared norm at most two required")
        return tuple(
            sum(v[i] * v[k] * mat[i][k] for i in range(5) for k in range(5)) / 2
            for mat in self.terms
        )

    @property
    def radius(self):
        return GAMMA * ALPHA * K * RATIO ** (len(self.terms) - 1) / (2 * (1 - RATIO))

    def enclosure(self, weights):
        mid = sum(self.contributions(weights))
        return mid - self.radius, mid + self.radius
