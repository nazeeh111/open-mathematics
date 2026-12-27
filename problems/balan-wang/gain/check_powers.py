"""Check the exponent bookkeeping for the eight-dimensional slab argument.

All entries are exponents of K and all comparisons are between powers.
Constants do not enter this calculation. It is not a checker of the
geometric inequalities or of the asymptotic theorem.
"""

from fractions import Fraction as F


def require(p, msg):
    if not p:
        raise ValueError(msg)


def verify(m=90000, angular=-450, product=270, narrow=300, first=4500, wide=40000):
    require(
        all(type(x) is int for x in [m, angular, product, narrow, first, wide]),
        "integer exponents",
    )
    require(0 < m < 100000 and angular < 0 < product, "hypothesis and angular range")
    require(0 < narrow < first < wide and 2 * wide < m, "window ordering")
    cutoff = -8
    far = -11
    # The counting estimates and the cost of omissions.
    short = max(F(10), F(7), F(10 + 7, 2) + 2)
    require(short <= 12, "seven-row change of measure")
    omitted = 12 - F(m, 96)
    error = max(12 - 3 * narrow, omitted)
    upper = error - 8 * cutoff - 6 * far
    require(7 + cutoff < 0, "conditioning of the seven original rows")
    require(F(7 * 10 + upper, 8) < 0 and 10 + far < 0, "irregular or sparse lists")
    require(
        0 < first + far and 0 < wide + far and -narrow < far,
        "absolute count thresholds",
    )
    require(first - m - 2 * cutoff < min(angular, cutoff), "auxiliary projection")
    require(first + F(m, 3) < wide and wide - m < cutoff, "changed normal")
    pairs = angular - 10
    require(10 - first < pairs and omitted < pairs, "diagonal or singular lists")
    deletion = pairs - 7
    loss = 14 - 2 * product
    require(loss < deletion, "coefficient cutoff")
    hole = cutoff - angular - F(product, 2)
    require(hole > narrow, "hole too short")
    lower = deletion - product
    require(upper < lower, "two probability estimates compatible")
    return dict(
        zip(
            (
                "short",
                "omitted",
                "pairs",
                "deletion",
                "loss",
                "hole",
                "lower",
                "upper",
                "margin",
            ),
            (short, omitted, pairs, deletion, loss, hole, lower, upper, lower - upper),
            strict=True,
        )
    )


if __name__ == "__main__":
    for name, k in verify().items():
        print(name, k)
