"""Verify short-horizon lower bounds and longer-horizon witness laws."""

import json
from fractions import Fraction as Q
from functools import lru_cache
from itertools import accumulate
from math import comb
from pathlib import Path

MASS_SCALE = 10**8
RATIO_SCALE = 10**7
TANGENT_SCALE = 2**18
SPECIAL_LAWS = {
    2: ((943, 222), (960, 338), (1000, 427)),
    3: ((724, 224), (804, 353), (1000, 352)),
    4: ((639, 276), (733, 240), (1000, 287)),
    5: ((556, 263), (699, 237), (1000, 245)),
}
RARE_LAW = ((321, 2503), (475, 1938), (582, 1015), (1000, 1696))


@lru_cache(maxsize=None)
def benchmark(n, index, power_scale):
    # Return B_n(index / TANGENT_SCALE) in units of TANGENT_SCALE**-n
    # and its derivative in units of TANGENT_SCALE**(1-n).
    power = index ** (n - 2)
    value = n * index * power_scale - power * index * (
        n * TANGENT_SCALE - (n - 2) * index
    )
    derivative = n * (power_scale - power * ((n - 1) * TANGENT_SCALE - (n - 2) * index))
    return value, derivative


def nonnegative_cut_slack(n, ratio, intercept, slope, power_scale):
    # Slack is convex, so its minimum is at zero or bracketed by opposite
    # derivative signs. The tangent at the right bracket is a lower bound.
    if slope * RATIO_SCALE >= n * ratio * MASS_SCALE:
        return intercept >= 0
    left, right = 0, TANGENT_SCALE
    scaled_slope = slope * RATIO_SCALE * power_scale
    scaled_ratio = ratio * MASS_SCALE
    while right - left > 1:
        middle = (left + right) // 2
        _, derivative = benchmark(n, middle, power_scale)
        if scaled_slope >= scaled_ratio * derivative:
            right = middle
        else:
            left = middle
    value, derivative = benchmark(n, right, power_scale)
    # Scale g(right/D) - g'(right/D)/D by the positive common
    # denominator RATIO_SCALE * MASS_SCALE * TANGENT_SCALE**n.
    return (
        RATIO_SCALE * power_scale * (intercept * TANGENT_SCALE + slope * (right - 1))
        >= scaled_ratio * (value - derivative)
    )


def short_lower(k, ratio, first, second):
    n = k + 2
    assert len(first) == len(second) == n
    for cdf in (first, second):
        assert all(isinstance(x, int) and 0 <= x <= MASS_SCALE for x in cdf)
        assert sorted(cdf) == cdf and cdf[-1] == MASS_SCALE
    assert second[0] == 0
    assert all(second[i] <= first[i - 1] for i in range(1, n))

    # In a common-uniform quantile coupling, first and second are the CDFs
    # of zero times u < v. The integral of a discrete tail is a tail sum.
    first_tail_sum = [0] + list(accumulate(MASS_SCALE - x for x in first))
    second_tail_sum = [0] + list(accumulate(MASS_SCALE - x for x in second))
    power_scale = TANGENT_SCALE ** (n - 1)
    for s in range(n - 1):
        for t in range(s + 1, n):
            high = (
                first_tail_sum[t - 1] - first_tail_sum[s]
                + second_tail_sum[-1] - second_tail_sum[t]
            )
            low = (first[s - 1] if s else 0) + second[t - 1]
            slope = k * MASS_SCALE - high + low
            assert slope >= 0
            assert nonnegative_cut_slack(n, ratio, high, slope, power_scale), (k, s, t)


def long_upper(k):
    n = k + 3
    integer_atoms = SPECIAL_LAWS.get(k, RARE_LAW)
    probability_scale = 1000 if k in SPECIAL_LAWS else 1000 * n
    atoms = [(Q(value, 1000), Q(mass, probability_scale)) for value, mass in integer_atoms]
    assert sum(mass for _, mass in atoms) <= 1

    online = [Q(0)] * 4
    for _ in range(n):
        online = [Q(0)] + [
            online[j] + sum(
                probability * max(0, value - online[j] + online[j - 1])
                for value, probability in atoms
            )
            for j in range(1, 4)
        ]

    previous = offline = Q(0)
    for i, (value, _) in enumerate(atoms):
        tail = sum(probability for _, probability in atoms[i:])
        capped = 3 - sum(
            (3 - j) * comb(n, j) * tail**j * (1 - tail)**(n - j)
            for j in range(3)
        )
        offline += (value - previous) * capped
        previous = value
    offset = n - 3 - n * sum(value * probability for value, probability in atoms)
    assert offset + offline > 0
    return (offset + online[3]) / (offset + offline)


def main():
    if not __debug__:
        raise SystemExit("Run this verifier without Python optimization (-O).")
    path = Path(__file__).with_name("marginals.jsonl")
    rows = [json.loads(line) for line in path.read_text().splitlines()]
    capacities = [k for k, *_ in rows]
    assert capacities == list(range(2, 70))
    for k, ratio_units, first, second in rows:
        ratio = Q(ratio_units, RATIO_SCALE)
        assert 0 < ratio < 1
        assert long_upper(k) < ratio, k
        short_lower(k, ratio_units, first, second)
        benchmark.cache_clear()
    print(f"Verified the second interior diagonal for every 2 <= k <= {max(capacities)}.")


if __name__ == "__main__":
    main()
