from fractions import Fraction
from math import comb


if not __debug__:
    raise RuntimeError("Run this verifier with Python assertions enabled.")

REWARDS = (0, 10, 11, 12)


def values(horizon, capacity, base_cdf, exponent, rewards=REWARDS):
    cdf = tuple(probability**exponent for probability in base_cdf)
    masses = tuple(high - low for low, high in zip((0,) + cdf, cdf))
    online = [Fraction(0)] * (capacity + 1)
    for _ in range(horizon):
        online = [Fraction(0)] + [
            sum(
                mass * max(online[slots], reward + online[slots - 1])
                for reward, mass in zip(rewards, masses)
            )
            for slots in range(1, capacity + 1)
        ]

    prophet = sum(
        (high - low)
        * sum(
            min(count, capacity)
            * comb(horizon, count)
            * (1 - probability) ** count
            * probability ** (horizon - count)
            for count in range(horizon + 1)
        )
        for low, high, probability in zip(rewards, rewards[1:], cdf)
    )
    return online[-1], prophet


def two_slot_policy_value(keep, policy):
    online = [Fraction(0)] * 3
    for accept_middle in policy:
        updated = [Fraction(0)]
        for slots, take_middle in enumerate(accept_middle, start=1):
            high_mass = keep * Fraction(21, 25)
            middle_mass = keep * Fraction(1, 20) * take_middle
            reject_mass = 1 - high_mass - middle_mass
            updated.append(
                reject_mass * online[slots]
                + middle_mass * (7 + online[slots - 1])
                + high_mass * (8 + online[slots - 1])
            )
        online = updated
    return online[-1]


def check_two_slot_thinning():
    base_cdf = (Fraction(11, 100), Fraction(4, 25), 1)
    rewards = (0, 7, 8)
    online, prophet = values(3, 2, base_cdf, 1, rewards)
    short_ratio = online / prophet
    assert short_ratio == Fraction(2230424, 2240359)

    breakpoints = (0, Fraction(73, 100), Fraction(89, 100), 1)
    policies = (
        ((1, 1), (1, 1), (1, 1), (1, 1)),
        ((1, 1), (1, 1), (0, 1), (0, 1)),
        ((1, 1), (1, 1), (0, 1), (0, 0)),
    )
    for low, high, policy in zip(breakpoints, breakpoints[1:], policies):
        samples = []
        for index in range(4):
            keep = low + (high - low) * Fraction(index, 3)
            if keep == 0:
                # The linear term of both values comes from one live draw.
                samples.append(4 * Fraction(707, 100) * (1 - short_ratio))
                continue
            cdf = tuple(1 - keep * (1 - mass) for mass in base_cdf)
            _, prophet = values(4, 2, cdf, 1, rewards)
            policy_value = two_slot_policy_value(keep, policy)
            samples.append((policy_value - short_ratio * prophet) / keep)

        first, second, third, fourth = samples
        second_scaled = 27 * second - 8 * first - fourth
        third_scaled = 27 * third - first - 8 * fourth
        bernstein = (
            first,
            (2 * second_scaled - third_scaled) / 18,
            (2 * third_scaled - second_scaled) / 18,
            fourth,
        )
        assert min(bernstein) > Fraction(47, 10000)
    print("Two-slot optimized thinning ratio increase certified on (0, 1]")


def main():
    adjacent_cdf = (Fraction(1, 3), Fraction(7, 8), Fraction(63, 64), 1)
    short_online, short_prophet = values(2, 1, adjacent_cdf, 3)
    long_online, long_prophet = values(3, 1, adjacent_cdf, 2)
    assert short_prophet == long_prophet
    assert long_online - short_online == Fraction(179066041, 10871635968)
    print("Adjacent online increase:", long_online - short_online)

    block_cdf = (Fraction(1, 5), Fraction(1, 3), Fraction(127, 128), 1)
    short_online, short_prophet = values(3, 2, block_cdf, 2)
    long_online, long_prophet = values(6, 2, block_cdf, 1)
    assert short_prophet <= long_prophet
    ratio_increase = long_online / long_prophet - short_online / short_prophet
    assert ratio_increase > 0
    print("Block ratio increase:", ratio_increase)

    rewards = (0, 5, 9)
    base_cdf = (Fraction(2, 5), Fraction(1, 2), 1)
    short_online, short_prophet = values(2, 1, base_cdf, 1, rewards)
    assert (short_online, short_prophet) == (7, Fraction(36, 5))
    ratio = short_online / short_prophet
    for keep in (Fraction(1, 4), Fraction(1, 2), Fraction(3, 5), Fraction(1)):
        thinned_cdf = tuple(1 - keep * (1 - mass) for mass in base_cdf)
        online, prophet = values(3, 1, thinned_cdf, 1, rewards)
        accept_positive = 15 - 9 * keep + Fraction(9, 5) * keep**2
        accept_highest = Fraction(29, 2) - 8 * keep + Fraction(3, 2) * keep**2
        assert online / keep == max(accept_positive, accept_highest)
        assert 1800 * (accept_positive - ratio * prophet / keep) == (
            750 - 1500 * keep + 475 * keep**2
        )
        assert 1800 * (accept_highest - ratio * prophet / keep) == (
            -150 + 300 * keep - 65 * keep**2
        )
    split = Fraction(3, 5)
    assert -1500 + 950 * split < 0
    assert 300 - 130 > 0
    assert 750 - 1500 * split + 475 * split**2 == 21
    assert -150 + 300 * split - 65 * split**2 == Fraction(33, 5)
    print("Optimized thinning ratio increase certified on (0, 1]")
    check_two_slot_thinning()


if __name__ == "__main__":
    main()
