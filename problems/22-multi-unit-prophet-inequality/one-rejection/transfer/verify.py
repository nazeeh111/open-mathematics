"""Verify same-optimizer transfer from one rejection to two."""

import argparse
import sys
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from decision import decision  # noqa: E402


SCALE = 10**20
DISCOVERY_SCALE = 10**14
BRACKET_RADIUS = 100


def ceil_div(numerator, denominator):
    return -(-numerator // denominator)


@dataclass(frozen=True)
class Interval:
    """An outward enclosure in units of 1/SCALE."""

    low: int
    high: int

    def __add__(self, other):
        return Interval(self.low + other.low, self.high + other.high)

    def __sub__(self, other):
        return Interval(self.low - other.high, self.high - other.low)

    def __mul__(self, other):
        assert self.low >= 0 and other.low >= 0
        return Interval(
            self.low * other.low // SCALE,
            ceil_div(self.high * other.high, SCALE),
        )

    def __truediv__(self, other):
        assert self.low >= 0 and other.low > 0
        return Interval(
            self.low * SCALE // other.high,
            ceil_div(self.high * SCALE, other.low),
        )

    def __pow__(self, exponent):
        assert exponent >= 1 and self.low >= 0
        denominator = SCALE ** (exponent - 1)
        return Interval(
            self.low**exponent // denominator,
            ceil_div(self.high**exponent, denominator),
        )

    def maximum(self, other):
        return Interval(max(self.low, other.low), max(self.high, other.high))


def whole(value):
    return Interval(value * SCALE, value * SCALE)


ZERO = whole(0)
ONE = whole(1)
TWO = whole(2)


def candidate_parameter(n):
    """Nominate the center of a rational bracket using floats only here."""
    low, high = 0.0, 1.0
    for _ in range(49):
        trial = (low + high) / 2
        x = 0.0
        for _ in range(n):
            q = min(1.0, x / ((n - 1) * trial)) ** (1 / n)
            step = n * (1 - trial) + (
                n * trial * q ** (n - 1) if q < 1 else trial + x
            )
            increment = step - x
            x = step
        if increment >= 1:
            low = trial
        else:
            high = trial
    return round(DISCOVERY_SCALE * (low + high) / 2)


def ratio_bracket(n):
    center = candidate_parameter(n)
    low = Fraction(center - BRACKET_RADIUS, DISCOVERY_SCALE)
    high = Fraction(center + BRACKET_RADIUS, DISCOVERY_SCALE)
    assert 0 < low < high < 1
    assert decision(n, low, 8) == ">=", (n, low)
    assert decision(n, high, 8) == "<", (n, high)
    return low, high


def rounded_root(numerator, denominator, degree, round_up):
    """Round (numerator / denominator) ** (1 / degree) to an integer."""
    target = numerator // denominator
    low = 0
    high = 1 << ((target.bit_length() + degree - 1) // degree)
    while high - low > 1:
        middle = (low + high) // 2
        if middle**degree <= target:
            low = middle
        else:
            high = middle
    return low + int(round_up and low**degree * denominator < numerator)


def endpoint_layers(n, ratio, round_up):
    """Bound the decision recurrence and its minimizing layers at fixed r."""
    scale = SCALE * ratio.denominator
    unit_ratio = SCALE * ratio.numerator
    loss = n * (scale - unit_ratio)
    gain = n * unit_ratio
    anchor = (n - 1) * unit_ratio
    layer_power = SCALE**n
    step_denominator = SCALE ** (n - 1)
    x = loss  # H(0), whose minimizing layer is zero and is omitted.
    layers = []
    for _ in range(n - 1):
        if x >= anchor:
            layers.append(SCALE)
            x = loss + unit_ratio + x
        else:
            layer = rounded_root(layer_power * x, anchor, n, round_up)
            layers.append(layer)
            numerator = gain * layer ** (n - 1)
            step = ceil_div(numerator, step_denominator) if round_up else numerator // step_denominator
            x = loss + step
    return layers[::-1]


def body(n, ratio_low, ratio_high):
    # H_r decreases in r and increases in x, so the high-r orbit gives
    # lower bounds and the low-r orbit gives upper bounds.
    q = [
        Interval(low, high)
        for low, high in zip(
            endpoint_layers(n, ratio_high, False),
            endpoint_layers(n, ratio_low, True),
        )
    ]
    assert all(0 < x.low <= x.high < SCALE for x in q)
    assert all(first.low > second.high for first, second in zip(q, q[1:]))

    widths = [ONE]
    for i, x in enumerate(q[1:]):
        preceding = ONE - q[0] if i == 0 else widths[-1]
        widths.append(preceding / x)
    total = sum(widths, ZERO)
    widths = [width / total for width in widths]

    # Values are savings 1-Y. An atom at a gap's upper end saves
    # the sum of all widths above it, exactly zero at the last atom.
    atoms = [(ONE, ONE - q[0])]
    suffix = ZERO
    layers = q + [ZERO]
    for i in range(len(q) - 1, -1, -1):
        atoms.append((suffix, layers[i] - layers[i + 1]))
        suffix = suffix + widths[i]
    return q, widths, atoms


def longer_ratio(n, ratio_low, ratio_high):
    q, widths, atoms = body(n, ratio_low, ratio_high)
    horizon = n + 1

    # Online savings from two required rejections, relative to unit mean.
    # With t=j, all remaining observations must be rejected, for zero
    # expected savings. With t>j, the vanishing rare draw is accepted.
    values = [ZERO] * 3
    for t in range(1, horizon + 1):
        previous = values
        values = [ZERO]
        for j in (1, 2):
            if t <= j:
                values.append(ZERO)
            else:
                values.append(sum(
                    (mass * previous[j].maximum(reward + previous[j - 1]) for reward, mass in atoms),
                    ZERO,
                ))

    # The prophet rejects the two smallest body observations. The number
    # of these above a layer is two if all N exceed it, one if N-1 do.
    rejected = sum(
        (
            width * (TWO * layer**horizon + whole(horizon) * (ONE - layer) * layer ** (horizon - 1))
            for width, layer in zip(widths, q)
        ),
        ZERO,
    )
    return (whole(horizon - 2) + values[2]) / (whole(horizon) - rejected)


def main():
    if not __debug__:
        raise SystemExit("Run the exact verifier without Python optimization (-O).")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--maximum", type=int, default=64, help="largest short horizon (default 64)")
    args = parser.parse_args()
    if args.maximum < 2:
        parser.error("the maximum short horizon must be at least two")

    smallest = None
    for n in range(2, args.maximum + 1):
        low, high = ratio_bracket(n)
        upper = Fraction(longer_ratio(n, low, high).high, SCALE)
        separation = low - upper
        assert separation > 0, (n, low, upper)
        if smallest is None or separation < smallest[0]:
            smallest = separation, n
    gap, horizon = smallest
    units = gap.numerator * 10**9 // gap.denominator
    print(f"Strict same-optimizer decreases verified for 2 <= n <= {args.maximum}.")
    print(f"Smallest certified separation is at n={horizon}, at least {units}/10^9.")


if __name__ == "__main__":
    main()
