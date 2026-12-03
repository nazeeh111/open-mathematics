"""Exact bounds for two extension families at the actual three-draw optimizer."""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "one-rejection" / "transfer"))
from verify import Interval, SCALE, ONE, body, ratio_bracket, whole


def millis(n):
    return Interval(n * SCALE // 1000, n * SCALE // 1000)


def loss(e):
    return whole(4) * e**3 - whole(2) * e**4


def capped(e):
    return whole(4) * e - loss(e)


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable interval checks.")
    (p, q), (a, c), _ = body(3, *ratio_bracket(3))
    theta = (whole(2) - p) * a
    assert a.high < theta.low and (theta + c * q).high < ONE.low
    prophet = whole(4) * c + a * capped(p) + c * capped(q)
    online = whole(3) - p * a + c + q * (ONE - theta)

    # Test the lower affine tangent to the tail-only trial slack at both
    # ends of [0,q]. Use positive quantities in interval multiplications.
    target, point = millis(913), millis(226)
    slope = whole(12) * point**2 - whole(8) * point**3
    intercept = online - target * prophet + c * target * loss(point) - c * target * slope * point
    assert intercept.low > 0
    assert (intercept + c * target * slope * q - c * q**2).low > 0

    e, dip = millis(217), millis(13)
    x = theta + c * e
    left = q + dip / (x - a)
    right = q - dip / (ONE - x)
    assert p.low >= left.high and left.low >= right.high and right.low >= e.high
    refined_online = online - c * q * e - dip
    refined_prophet = (whole(4) * c * (ONE - e) + a * capped(p)
                       + (x - a) * capped(left) + (ONE - x) * capped(right)
                       + c * capped(e))
    bound = refined_online / refined_prophet
    assert bound.high * 10000 < 9111 * SCALE
    print("All highest-atom moves have ratio > 0.913; the refined law has ratio < 0.9111.")


if __name__ == "__main__":
    main()
