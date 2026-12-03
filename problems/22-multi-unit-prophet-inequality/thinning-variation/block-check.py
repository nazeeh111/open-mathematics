"""Replay the two block comparisons with rational finite laws."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb


CASES = (
    (1, 1, ((0, Q(1, 3)), (2, Q(2, 3)))),
    (2, 1, ((0, Q(1, 2)), (1, Q(1, 3)), (5, Q(1, 6)))),
    (2, 2, ((0, Q(1, 4)), (Q(1, 3), Q(1, 2)), (3, Q(1, 4)))),
    (3, 2, ((0, Q(1, 7)), (2, Q(2, 7)), (6, Q(4, 7)))),
    (4, 1, ((1, Q(2, 5)), (3, Q(1, 5)), (10, Q(2, 5)))),
    (5, 3, ((0, Q(1, 4)), (Q(1, 2), Q(2, 5)), (2, Q(1, 5)), (9, Q(3, 20)))),
    (6, 6, ((0, Q(3, 5)), (5, Q(2, 5)))),
)


def bellman(law, horizon, capacity):
    values = [[Q(0)] * (capacity + 1)]
    for _ in range(horizon):
        prior = values[-1]
        values.append([Q(0)] + [
            sum(mass * max(prior[j], reward + prior[j - 1]) for reward, mass in law)
            for j in range(1, capacity + 1)
        ])
    return values


def prophet(distributions, capacity):
    """Enumerate reward histograms, then sum the largest occupied entries."""
    support = sorted({reward for law in distributions for reward, _ in law}, reverse=True)
    index = {reward: j for j, reward in enumerate(support)}
    histograms = {(0,) * len(support): Q(1)}
    for law in distributions:
        updated = defaultdict(Q)
        for histogram, probability in histograms.items():
            for reward, mass in law:
                counts = list(histogram)
                counts[index[reward]] += 1
                updated[tuple(counts)] += probability * mass
        histograms = updated
    total = Q(0)
    for histogram, probability in histograms.items():
        slots = capacity
        pay = Q(0)
        for reward, hits in zip(support, histogram):
            chosen = min(slots, hits)
            pay += chosen * reward
            slots -= chosen
        total += probability * pay
    return total


def two_draw_maximum(law):
    maximum = defaultdict(Q)
    for (first, p), (second, q) in product(law, repeat=2):
        maximum[max(first, second)] += p * q
    return tuple(sorted(maximum.items()))


def mixed_maximum(law, pairs, probability):
    mixture = defaultdict(Q)
    for reward, mass in law:
        mixture[reward] += (1 - probability) * mass
    for reward, mass in pairs:
        mixture[reward] += probability * mass
    return tuple(sorted((reward, mass) for reward, mass in mixture.items() if mass))


def first_qualifying(law, pair_probability, thresholds, capacity):
    """Simulate the short thresholds on the original draws of each block."""
    outcomes = []
    for first, p in law:
        outcomes.append(((first,), (1 - pair_probability) * p))
        outcomes.extend(((first, second), pair_probability * p * q) for second, q in law)
    values = [Q(0)] * (capacity + 1)
    for short_prior in thresholds[:-1]:
        prior = values
        values = [Q(0)]
        for slots in range(1, capacity + 1):
            cutoff = short_prior[slots] - short_prior[slots - 1]
            expected = Q(0)
            for block, mass in outcomes:
                reward = next((x for x in block if x >= cutoff), None)
                expected += mass * (
                    prior[slots] if reward is None else reward + prior[slots - 1]
                )
            values.append(expected)
    return values[-1]


def capped_count(horizon, capacity, q):
    return sum(
        min(capacity, hits) * comb(horizon, hits) * q**hits * (1 - q)**(horizon - hits)
        for hits in range(horizon + 1)
    )


def binomial_mass(horizon, hits, q):
    if not 0 <= hits <= horizon:
        return Q(0)
    return comb(horizon, hits) * q**hits * (1 - q)**(horizon - hits)


def check_case(n, k, law):
    assert sum(p for _, p in law) == 1
    assert all(x >= 0 and p > 0 for x, p in law)
    mean = sum(x * p for x, p in law)
    N = n + 1
    pair_probability = Q(1, n)
    pair_law = two_draw_maximum(law)
    short_law = mixed_maximum(law, pair_law, pair_probability)
    short_values = bellman(short_law, n, k)
    online = bellman(law, 2 * n + 1, k)
    offline = [prophet([law] * t, k) for t in range(2 * n + 2)]
    D = [values[k] for values in online]
    P = offline
    short_online = short_values[n][k]
    short_offline = prophet([short_law] * n, k)
    assert P[N] > 0 and short_offline > 0

    weights = [binomial_mass(n, j, pair_probability) for j in range(n + 1)]
    mean_pairs = sum(j * mass for j, mass in enumerate(weights))
    variance = sum((j - 1)**2 * mass for j, mass in enumerate(weights))
    assert mean_pairs == 1 and variance == 1 - Q(1, n)
    average_online = sum(mass * D[n + j] for j, mass in enumerate(weights))
    average_offline = sum(mass * P[n + j] for j, mass in enumerate(weights))

    simulated = first_qualifying(law, pair_probability, short_values, k)
    simulation_allowance = Q(k, n) * mean
    assert 0 <= short_online - simulated <= simulation_allowance
    assert simulated <= average_online <= D[N]
    assert short_online <= average_online + simulation_allowance <= D[N] + simulation_allowance

    # Compare the independent histogram prophet computation to its layer form.
    levels = sorted({Q(0)} | {reward for reward, _ in law})
    layers = [(hi - lo, sum(mass for reward, mass in law if reward >= hi))
              for lo, hi in zip(levels, levels[1:])]
    curvature_allowance = Q(k + 1, n * N) * P[N]
    for t in range(n, 2 * n + 1):
        curvature = 2 * P[t] - P[t - 1] - P[t + 1]
        reconstructed = Q(0)
        for width, q in layers:
            binomial_curvature = q**2 * binomial_mass(t - 1, k - 1, q)
            assert binomial_curvature == Q(k * (k + 1), t * (t + 1)) * binomial_mass(
                t + 1, k + 1, q
            )
            assert binomial_curvature == (
                2 * capped_count(t, k, q) - capped_count(t - 1, k, q)
                - capped_count(t + 1, k, q)
            )
            reconstructed += width * binomial_curvature
        assert 0 <= curvature == reconstructed <= curvature_allowance

    center_slope = (P[N + 1] - P[N - 1]) / 2
    for count in range(n, 2 * n + 1):
        offset = count - N
        affine = P[N] + offset * center_slope
        assert 0 <= affine - P[count] <= curvature_allowance * offset**2 / 2
    curvature_loss = P[N] - average_offline
    curvature_budget = curvature_allowance * variance / 2
    assert 0 <= curvature_loss <= curvature_budget

    conditional_average = Q(0)
    collision_budget = Q(k - 1, n * N) * P[N]
    for j, mass in enumerate(weights):
        count = n + j
        merged = prophet([law] * (n - j) + [pair_law] * j, k)
        conditional_average += mass * merged
        bound = Q(0) if j == 0 else Q((k - 1) * j, count * (count - 1)) * P[count]
        assert 0 <= P[count] - merged <= bound
        assert bound <= j * collision_budget
    assert conditional_average == short_offline
    collision_loss = average_offline - short_offline
    assert 0 <= collision_loss <= collision_budget

    h = (Q(k - 1) + (k + 1) * variance / 2) / (n * N)
    assert h * P[N] == curvature_budget + collision_budget
    assert short_offline >= (1 - h) * P[N]
    # The individual short ratio is at least the worst-case ratio in (2).
    assert (1 - h) * short_online / short_offline <= (
        D[N] / P[N] + Q(k, n) * mean / P[N]
    )


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization (-O).")
    for n, k, law in CASES:
        check_case(n, k, law)
        print(f"n={n}, k={k}: certified (1), (2), curvature, and collision bounds.")
    print(f"Replayed {len(CASES)} finite-law cases with exact rational arithmetic.")


if __name__ == "__main__":
    main()
