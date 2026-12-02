"""Prove a lower or strict upper bound for val(n-1,n) by integer arithmetic."""
import argparse
from fractions import Fraction


def decision(n, ratio, precision):
    # Each bound is an integer multiple of 1/scale. The parameters in H
    # have exact integer representations in these units.
    scale = ratio.denominator * 10**precision
    unit_ratio = ratio.numerator * 10**precision
    loss = n * (scale - unit_ratio)
    gain = n * unit_ratio
    anchor = (n - 1) * unit_ratio

    def step(x, round_up):
        if x >= anchor:
            return loss + unit_ratio + x
        target = gain**n * x**(n - 1)
        divisor = anchor**(n - 1)
        lo, hi = 0, gain + 1
        while hi - lo > 1:
            trial = (lo + hi) // 2
            if trial**n * divisor <= target:
                lo = trial
            else:
                hi = trial
        return loss + lo + int(round_up and lo**n * divisor < target)

    low = high = 0
    for _ in range(n - 1):
        low, high = step(low, False), step(high, True)
    # H(x)-x is nondecreasing, including across the clipped-root branch.
    if step(low, False) - low >= scale:
        return ">="
    if step(high, True) - high < scale:
        return "<"
    return "undetermined at this precision"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="horizon, at least two")
    parser.add_argument("ratio", type=Fraction, help="rational trial value strictly between 0 and 1")
    parser.add_argument("--precision", type=int, default=16, help="extra decimal digits")
    args = parser.parse_args()
    if args.n < 2 or not 0 < args.ratio < 1 or args.precision < 0:
        parser.error("require n >= 2, 0 < ratio < 1 and precision >= 0")
    result = decision(args.n, args.ratio, args.precision)
    if result.startswith("undetermined"):
        raise SystemExit(result)
    print(f"val({args.n-1},{args.n}) {result} {args.ratio}")
