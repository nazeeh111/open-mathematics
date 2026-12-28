"""Check the two tables of powers in the slab proof with exact arithmetic.

A pair (a,b) represents K^a xi^b with xi growing faster than every
power of log m and slower than every positive power of K. An error
ratio must have lexicographically negative powers. The geometry and
the inequalities being compared are inputs, not verified by this code.
"""
from dataclasses import dataclass, replace
from fractions import Fraction as F


def require(test, name):
    if not test:
        raise ValueError(name)


@dataclass(frozen=True, order=True)
class Powers:
    main: F
    slack: F = F(0)

    def __post_init__(self):
        require(all(type(q) in (int, F) for q in (self.main, self.slack)),
                "rational powers only")

    def __mul__(self, other):
        return Powers(self.main + other.main, self.slack + other.slack)

    def __truediv__(self, other):
        return Powers(self.main - other.main, self.slack - other.slack)

    def __pow__(self, exponent):
        require(type(exponent) in (int, F), "rational power only")
        return Powers(exponent * self.main, exponent * self.slack)

    def __str__(self):
        return f"({self.main}, {self.slack})"


ONE, K, XI = Powers(0), Powers(1), Powers(0, 1)


@dataclass(frozen=True)
class Scales:
    cost: Powers
    angle: Powers
    singular: Powers
    coefficient: Powers
    product: Powers
    narrow: Powers
    first: Powers
    wide: Powers


def parameters(nu):
    require(type(nu) is int and nu in (1, 2), "norm index")
    alpha = F(nu, nu + 1)
    theta = alpha / 2
    u = 3 + alpha
    k, delta, n = (14, 14, 210) if nu == 1 else (8, 9, 109)
    require(delta * (1 - F(1, 2 * nu) - F(2, k)) == 4 + F(1, nu), "angle balance")
    require(delta + (2*delta + 2*u + k) / theta == n, "density balance")
    return theta, u, k, delta, n


def profile(nu):
    theta, u, k, delta, _ = parameters(nu)
    cost = K**delta * XI**10
    angle = K / cost
    singular = (K**u * cost * XI)**(-1 / theta)
    coefficient = K * (K**2 * cost)**F(1, 2*nu) * XI
    product = K**k * XI
    narrow = (cost * product * XI)**F(2, k)
    first = cost * XI
    wide = first * XI / singular
    return Scales(cost, angle, singular, coefficient, product, narrow, first, wide)


def verify(nu, **changes):
    """Test every strict comparison, allowing exact perturbations of the scales."""
    theta, u, k, _, n = parameters(nu)
    require(all(type(p) is Powers for p in changes.values()), "supply pairs of powers")
    require(set(changes) <= set(Scales.__annotations__), "scale name")
    s = replace(profile(nu), **changes)
    require(ONE < s.narrow < s.first < s.wide, "width order")
    require(s.singular < K**(-3) and s.coefficient > ONE, "cutoffs")
    require(s.angle * s.cost == K, "angular mass identity")
    m = (K * XI)**n
    count, cutoff = K**40, K**F("3.1")
    # The surplus e is at least m. Substituting m for e here makes the
    # estimates weaker and also covers a possible switch to the complement.
    preliminary = {
        "mixed rectangle": K**3 * s.wide / m,
        "large U": K**3 / cutoff,
        "large M": K**3 / count,
        "angle tends to zero": s.angle * cutoff,
        "projection": K**3 * s.first * count / (m * s.angle),
        "narrow width grows": cutoff / s.narrow,
        "moving a direction": count * s.wide / m,
    }
    ratios = {
        "diagonal": s.cost / s.first,
        "short pair": s.cost * K**u * s.singular**theta,
        "two coefficients": s.cost * K**(2 + 2*nu) / s.coefficient**(2*nu),
        "rotation": s.first / (s.singular * s.wide),
        "product": K**k / s.product,
        "narrow error": s.angle * s.coefficient * s.narrow,
        "repeated labels": s.cost * s.product / s.narrow**(k // 2),
        "density": s.cost * s.product * K**u * (s.wide / m)**theta,
    }
    for key, pair in (preliminary | ratios).items():
        require(pair < ONE, key)
    return ratios


def necessary(nu, k):
    """Infimum allowed by the eight scale comparisons at even moment k.

    Auxiliary restrictions are omitted. This is a lower bound on N for
    this particular calculation, with no claim on the optimal design rate.
    """
    theta, u, _, _, _ = parameters(nu)
    require(type(k) is int and k >= 4 and k % 2 == 0, "moment order")
    slope = 1 - F(1, 2 * nu) - F(2, k)
    if slope <= 0:
        return None
    delta = (4 + F(1, nu)) / slope
    return delta + (2 * delta + k + 2 * u) / theta


def lower_limit(nu):
    """Search stops when the increasing lower bound rules out larger orders."""
    theta, u, _, _, _ = parameters(nu)
    best, order = None, None
    k = 4
    while best is None or (k + 2*u) / theta < best:
        value = necessary(nu, k)
        if value is not None and (best is None or value < best):
            best, order = value, k
        k += 2
    return best, order


if __name__ == "__main__":
    for nu in (1, 2):
        print("norm index", nu, "gain", F(1, parameters(nu)[-1]), "up to logarithms")
        for key, value in vars(profile(nu)).items():
            print(f"  {key:<20} {value}")
        print("Error ratios")
        for key, value in verify(nu).items():
            print(f"  {key:<20} {value}")
        print("minimum allowed N and minimizing k", *lower_limit(nu))
