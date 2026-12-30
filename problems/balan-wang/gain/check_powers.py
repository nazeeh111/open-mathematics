"""Rational arithmetic for the all-norm extrapolation bound.

Here x = 1-1/q for the data norm q. A list of even integers specifies
which moment tests are used as the width increases. The infimum of the
required leading powers is a limit of this proof, not an attainable score.
The seven intervals below prove a single explicit bound for every real x.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as F


def require(test, name):
    if not test:
        raise ValueError(name)


def rational(q):
    require(type(q) in (int, F), "exact rational required")
    return F(q)


def position(x):
    x = rational(x)
    require(0 <= x <= 1, "expected 0 <= x <= 1")
    return x


def exponent(x):
    x = position(x)
    return max(F(43, 2)+12*x, F(31, 2)+24*x)


def delta(x, k):
    x = position(x)
    require(type(k) is int and k >= 4 and k % 2 == 0, "first moment")
    slope = 1-x/2-F(2, k)
    require(slope > 0, "no positive slope")
    return (3+x)/slope


def ordered(seq):
    require(type(seq) is tuple and len(seq) >= 1 and
            all(type(i) is int and i >= 2 and i % 2 == 0 for i in seq)
            and seq == tuple(sorted(set(seq), reverse=True)), "decreasing even orders")


def width(d, j):
    return 2+2*(d+int(j == 2))/j


def limits(x, seq):
    """The limiting power required by each interval as the mean order tends to zero."""
    ordered(seq)
    d = delta(x, seq[0])
    ends = [width(d, j) for j in seq[1:]]+[2*d+4]
    return tuple(d+4+j+w for j, w in zip(seq, ends, strict=True))


def optimum(x):
    """Minimax over all lists. For a fixed first order work backwards."""
    x = position(x)
    best = None
    k = 4
    while best is None or k+6 < best[0]:
        if 1-x/2-F(2, k) > 0:
            d = delta(x, k)
            costs = {}
            for j in range(2, k+1, 2):
                start = d+4+j
                options = [(start+2*d+4, (j,))]
                for h, (rest, seq) in costs.items():
                    options.append((max(start+width(d, h), rest), (j,)+seq))
                costs[j] = min(options, key=lambda pr: (pr[0], len(pr[1]), pr[1]))
            if best is None or costs[k][0] < best[0]:
                best = costs[k]
        k += 2
    require(best[0] == max(limits(x, best[1])), "reconstructed route")
    return best


# x, orders, limiting exponent, and the convenient denominator for the bound.
SPECIAL = (
    (F(0), (10, 6, 2), F(85, 4), F(43, 2)),
    (F(1, 2), (14, 8, 2), F(464, 17), F(55, 2)),
    (F(1), (22, 14, 4, 2), F(118, 3), F(79, 2)),
)
COVER = (
    (F(0), F(1, 4), (10, 6, 2)),
    (F(1, 4), F(3, 8), (12, 8, 2)),
    (F(3, 8), F(1, 2), (14, 12, 8, 2)),
    (F(1, 2), F(3, 4), (14, 8, 2)),
    (F(3, 4), F(7, 8), (18, 16, 10, 2)),
    (F(7, 8), F(15, 16), (20, 12, 2)),
    (F(15, 16), F(1), (22, 20, 12, 2)),
)
ORDER = F(1, 4096)
BUFFER = F(1, 50)


@dataclass(frozen=True, order=True)
class Powers:
    """A monomial in K and xi, ordered by leading and then slack exponent."""
    main: F
    slack: F = F(0)

    def __post_init__(self):
        rational(self.main)
        rational(self.slack)

    def __mul__(self, other):
        return Powers(self.main+other.main, self.slack+other.slack)

    def __truediv__(self, other):
        return Powers(self.main-other.main, self.slack-other.slack)

    def __pow__(self, power):
        p = rational(power)
        return Powers(p*self.main, p*self.slack)

    def __str__(self):
        return f"({self.main}, {self.slack})"


ONE, K, XI = Powers(F(0)), Powers(F(1)), Powers(F(0), F(1))


def verify(x, seq, *, a=ORDER, gap=BUFFER, slack=7):
    """Check every scale comparison for a positive mean order."""
    x, a, gap = position(x), rational(a), rational(gap)
    require(0 < a < F(1, 4) and gap > 0, "positive order and gap")
    ordered(seq)
    k = seq[0]
    d = delta(x, k)
    theta = (1-a)/(1+a)
    m = K**(exponent(x)-gap)
    cost = K**d * XI**slack
    cutoff = (K**4 * cost * XI)**(-1/theta)
    coefficient = K * (K**2 * cost)**(x/2) * XI
    first = cost * XI
    wide = first * XI / cutoff
    widths = [(cost * K**(j+int(j == 2)) * XI**2)**F(2, j) for j in seq]
    require(all(ONE < a0 < b for a0, b in zip(widths, widths[1:]+[wide], strict=True)),
            "width order")
    hmin = ONE/(K**2 * XI)
    vmax = K**3 * XI
    ratios = {
        "area loss": K**2*hmin,
        "upper truncation": K**3/vmax,
        "initial density": wide/(m*hmin),
        "angle": vmax/cost,  # V <= r h² K³ xi and h bounded
        "projection": first*cost/(m*hmin**2),
        "minimum width": vmax/(widths[0]*m),
        "diagonal": cost/first,
        "small pair": cost*K**4*cutoff**theta,
        "rotation": first/(cutoff*wide),
        "threshold": coefficient*widths[0]/cost,
        "prefix products": ONE/XI,
    }
    if x > 0:
        ratios["large coefficients"] = cost*K**2*(K/coefficient)**(2/x)
    else:
        ratios["large coefficients"] = K/coefficient
    for j, w, u in zip(seq, widths, widths[1:]+[wide], strict=True):
        active = K**j * XI
        ratios[f"repeated {j}"] = cost * active * K**int(j == 2) / w**(j//2)
        ratios[f"density {j}"] = cost * active * K**4 * (u/m)**theta
    for name, val in ratios.items():
        require(val < ONE, f"{name}: exponent {val} is not negative")
    return ratios


def check_cover(rows=COVER):
    """Convexity puts each cost below its chord. The target is affine on each interval."""
    start = F(0)
    gaps = []
    for lo, hi, seq in rows:
        require(start == lo < hi <= 1 and not lo < F(1, 2) < hi, "interval cover")
        vals = []
        for x in (lo, hi):
            d = delta(x, seq[0])
            require(3 < d < 10 and 1-x/2-F(2, seq[0]) >= F(3, 10), "angle budget")
            base = limits(x, seq)
            vals.append(exponent(x)-max(base))
            require(len(verify(x, seq)) == 12+2*len(seq), "scale tests")
            # At positive order the extra requirements divided by theta
            # cost at most 40 (1/theta - 1) in each of the seven cases.
            require(d+4+seq[0] < 40 and 2*d+8+seq[-1] < 40, "continuity allowance")
        gaps.append(min(vals))
        start = hi
    require(start == 1, "missing endpoint")
    require(min(gaps) >= F(1, 18) > BUFFER+40*2*ORDER/(1-ORDER), "uniform gap")
    return gaps


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=F, help="rational value of 1-1/q in [0,1]")
    x0 = parser.parse_args().x
    for x, seq, n, bound in SPECIAL:
        require(exponent(x) == bound and n == optimum(x)[0] == max(limits(x, seq)),
                "minimum limiting exponent")
        print(f"x={x}  infimum {n}  orders {seq}  explicit gain {1/bound}")
    gaps = check_cover()
    for (lo, hi, seq), gap in zip(COVER, gaps, strict=True):
        print(f"[{lo},{hi}]  orders {seq}  endpoint margin {gap}")
    print("The seven intervals cover [0,1] with strictly positive margin.")
    if x0 is not None:
        n, seq = optimum(x0)
        print(f"x={x0}  orders {seq}  limiting cost {n}  explicit gain {1/exponent(x0)}")


if __name__ == "__main__":
    main()
