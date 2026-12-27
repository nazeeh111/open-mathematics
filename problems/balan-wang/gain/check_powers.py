"""Exact exponent arithmetic for the extrapolation theorem.

The program checks the stated numerical implications. It takes the
geometric estimates as inputs and makes no finite threshold claim.
"""

from fractions import Fraction as F


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify(
    m=31000,
    first=800,
    wide=15000,
    narrow=290,
    angular=-650,
    product=690,
    truncation=-14000,
    cutoff=-14,
    far=-14,
):
    numbers = (m, first, wide, narrow, angular, product, truncation, cutoff, far)
    require(all(type(z) is int for z in numbers), "integer exponents")
    require(0 < m < 32000, "absorb the logarithm")
    require(0 < narrow < first < wide < m and angular < 0 < product, "scale ordering")
    require(truncation < cutoff < -13 and far < -13, "conditioning and eligible lists")
    # P = S1/S14 <= C K^13, S0/S1 <= C K^2.
    density = 2 * (wide - m - truncation)
    singular = F(truncation, 8)
    moment = 5 + max(-6 * narrow, density, singular)
    upper = moment - 14 * cutoff - 12 * far  # after removing P
    require(density < 0 and 13 * 15 + 13 + upper < 0, "discarded irregular tuples")
    require(first + far > 0 and narrow + far > 0, "absolute count thresholds")
    require(first - m - 2 * cutoff < min(angular, cutoff), "auxiliary projection")
    require(first - truncation < wide and wide - m < cutoff, "changed normal")
    pairs = angular - 13
    omitted = 13 + 5 + singular
    require(13 - first < pairs and omitted < pairs, "diagonal or singular tuples")
    deletion = pairs - 13
    loss = 13 - product
    require(loss < deletion, "coefficient cutoff")
    hole = cutoff - angular - F(product, 2)
    require(hole > narrow, "hole too narrow")
    lower = deletion - product  # also after removing P
    require(lower > upper, "probabilities compatible")
    return {
        "density": density,
        "singular": singular,
        "omitted": omitted,
        "pairs": pairs,
        "deletion": deletion,
        "loss": loss,
        "hole": hole,
        "lower": lower,
        "upper": upper,
        "margin": lower - upper,
    }


if __name__ == "__main__":
    for name, k in verify().items():
        print(name, k)
