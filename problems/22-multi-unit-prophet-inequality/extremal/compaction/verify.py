"""Exact replay of an obstruction to thinning followed by recompaction."""

from fractions import Fraction as Q
from math import comb


def call(body, rare_mean, threshold):
    return rare_mean + sum(
        mass * max(0, reward - threshold) for reward, mass in body
    )


def capped_binomial(n, k, q):
    return sum(
        min(k, hits) * comb(n, hits) * q**hits * (1 - q)**(n - hits)
        for hits in range(n + 1)
    )


def reachable_thresholds(n, k, body, rare_mean):
    values = [[Q(0)] * (k + 1)]
    for _ in range(n):
        prior = values[-1]
        values.append([Q(0)] + [
            prior[slots] + call(
                body, rare_mean, prior[slots] - prior[slots - 1]
            )
            for slots in range(1, k + 1)
        ])

    thresholds = {Q(0)}
    for accepted in range(k):
        for rejected in range(n - k):
            left_after_current = n - accepted - rejected - 1
            slots = k - accepted
            prior = values[left_after_current]
            thresholds.add(prior[slots] - prior[slots - 1])
    return values[n][k], sorted(thresholds)


def compact(n, k, body, rare_mean):
    online, nodes = reachable_thresholds(n, k, body, rare_mean)
    calls = [call(body, rare_mean, x) for x in nodes]
    slopes = [
        (left_call - right_call) / (right - left)
        for left, right, left_call, right_call in zip(
            nodes, nodes[1:], calls, calls[1:]
        )
    ]
    survival = [Q(1), *slopes, Q(0)]
    assert all(a >= b for a, b in zip(survival, survival[1:]))
    compact_body = [
        (node, a - b)
        for node, a, b in zip(nodes, survival, survival[1:])
        if a > b
    ]
    tail = calls[-1]
    offline = n * tail + sum(
        (right - left) * capped_binomial(n, k, q)
        for left, right, q in zip(nodes, nodes[1:], slopes)
    )
    assert all(call(compact_body, tail, x) == prior
               for x, prior in zip(nodes, calls))
    assert reachable_thresholds(n, k, compact_body, tail) == (online, nodes)
    return online, offline, compact_body, tail


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization (-O).")
    n, k = 11, 6
    seed = [(Q(0), Q(4, 13)), (Q(1), Q(9, 13))]
    short_online, short_offline, short_body, short_tail = compact(
        n, k, seed, Q(3, 10)
    )
    assert short_body == [
        (Q(0), Q(4, 13)),
        (Q(24066333, 24134045), Q(3315273, 4833869)),
        (Q(2193, 1690), Q(406272, 62840297)),
    ]
    assert short_tail == Q(3, 10)

    retention = Q(n, n + 1)
    thinned = [(x, retention * p) for x, p in short_body if x > 0]
    thinned.insert(0, (Q(0), 1 - sum(p for _, p in thinned)))
    long_online, long_offline, _, _ = compact(
        n + 1, k, thinned, retention * short_tail
    )

    short_ratio = short_online / short_offline
    long_ratio = long_online / long_offline
    assert Q(971979, 10**6) < short_ratio < Q(971980, 10**6)
    assert Q(972139, 10**6) < long_ratio < Q(972140, 10**6)
    assert long_ratio - short_ratio > Q(1, 10**4)
    assert long_online <= short_online
    print("Verified that thinning and recompaction raise the ratio by over 1/10000.")


if __name__ == "__main__":
    main()
