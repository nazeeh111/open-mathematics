"""Check the scale comparisons in the slab proof with exact arithmetic.

A pair (a,b) represents K^a xi^b with xi growing faster than every
power of log m and slower than every positive power of K. An error
ratio must have lexicographically negative powers. The geometry and
the inequalities being compared are inputs, not verified by this code.
"""
from dataclasses import dataclass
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
class Plan:
    nu: int
    theta: F
    u: F
    delta: F
    n: F
    orders: tuple[int, ...]


def plan(nu):
    require(type(nu) is int and nu in (1, 2), "norm index")
    if nu == 1:
        return Plan(1, F(1, 2), F(4), F(10), F(640, 9), (20, 18, 14, 2))
    return Plan(2, F(1), F(9, 2), F(98, 17), F(481, 17), (14, 8, 2))


def profile(nu, *, slack=7, orders=None, exponent=None):
    c = plan(nu)
    p = c.orders if orders is None else orders
    require(type(p) is tuple and len(p) >= 1 and
            all(type(j) is int and j >= 2 and j % 2 == 0 for j in p)
            and p == tuple(sorted(set(p), reverse=True)), "moment orders")
    cost = K**c.delta * XI**slack
    singular = (K**c.u * cost * XI)**(-1/c.theta)
    coefficient = K * (K**2 * cost)**F(1, 2*nu) * XI
    first = cost * XI
    wide = first * XI / singular
    widths = [(cost * K**(j+int(j == 2)) * XI**2)**F(2, j) for j in p]
    m = (K * XI)**(c.n if exponent is None else exponent)
    return c, p, m, cost, singular, coefficient, first, wide, widths


def verify(nu, **options):
    c, orders, m, cost, eta, coef, R, T, w = profile(nu, **options)
    require(c.delta*(1-F(1, 2*nu)-F(2, orders[0])) >= 3+F(1, nu),
            "insufficient first order")
    require(all(ONE < a < b for a, b in zip(w, w[1:]+[T], strict=True)), "width order")
    require(ONE < R < T < m and eta < ONE and coef > ONE, "primary scales")
    vh = K**F(31, 10)
    hmin = ONE / (K**2 * XI)
    # Both bin sizes lie between a constant multiple of hmin and a
    # constant. V is bounded below up to logs. Use e >= m throughout.
    ratios = {
        "area loss": K**2*hmin,
        "upper truncation": K**3/vh,
        "initial density": T/(m*hmin),
        "angle": vh/(cost*hmin),
        "projection": (R/(m*hmin))/(hmin/cost),
        "minimum width": vh/(w[0]*m),
        "diagonal": cost/R,
        "small pair": cost*K**c.u*eta**c.theta,
        "large coefficients": cost*K**(2+2*nu)/coef**(2*nu),
        "rotation": R/(eta*T),
        "threshold": coef*w[0]/cost,
        "prefix products": ONE/XI,
    }
    for j, a, b in zip(orders, w, w[1:]+[T], strict=True):
        product = K**j*XI
        ratios[f"repeated {j}"] = cost * product * K**int(j == 2) / a**(j//2)
        ratios[f"density {j}"] = cost * product * K**c.u * (b/m)**c.theta
    for key, value in ratios.items():
        require(value < ONE, f"{key}: exponent {value} is not negative")
    return ratios


def necessary(nu, k):
    """Smallest main power of m for a fixed largest order and the stated tests.

    Optimize over decreasing sequences of even orders by working backwards.
    The estimate ignores preliminary tests and logarithmic slack.
    """
    c = plan(nu)
    require(type(k) is int and k >= 4 and k % 2 == 0, "moment order")
    slope = 1 - F(1, 2*nu) - F(2, k)
    if slope <= 0:
        return None
    delta = (3 + F(1, nu))/slope
    final = delta+(delta+c.u)/c.theta
    minimum = {}
    for j in range(2, k+1, 2):
        density = (delta+c.u+j)/c.theta
        best = final + density
        for i in range(2, j, 2):
            nxt = 2+2*(delta+int(i == 2))/i
            best = min(best, max(nxt+density, minimum[i]))
        minimum[j] = best
    return minimum[k]


def lower_limit(nu):
    """The first density test grows at least as (k+u)/theta."""
    c = plan(nu)
    best, order = None, None
    k = 4
    while best is None or (k+c.u)/c.theta < best:
        n = necessary(nu, k)
        if n is not None and (best is None or n < best):
            best, order = n, k
        k += 2
    return best, order


def main():
    for nu in (1, 2):
        c, p, m, gamma, eta, L, R, T, widths = profile(nu)
        print("norm", nu, "gain", 1/c.n, "up to logarithms")
        print("m", m, "Gamma", gamma, "eta", eta, "L", L, "R", R, "T", T)
        print("widths", " ".join(f"{j}: {z}" for j, z in zip(p, widths, strict=True)))
        for key, val in verify(nu).items():
            print(f"  {key:<20} {val}")
        value, order = lower_limit(nu)
        require((value, order) == (c.n, c.orders[0]), "first order")
        print("minimum allowed N and first order", value, order)


if __name__ == "__main__":
    main()
