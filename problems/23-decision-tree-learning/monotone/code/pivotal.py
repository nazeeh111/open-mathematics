"""Replay signed synthesis and the exact contribution of missed edges."""
from fractions import Fraction as F
from random import Random
import json
from learner import predict, require, support, value
from queries import label, shapes
from signed import unate, signs


def coverage(n, rng):
    all_calls = failures = points = probes = worst = 0
    eps = F(1, 4)
    for shape in shapes(n):
        target = label(shape, iter(range(n)))
        flip = rng.getrandbits(n)
        table = [value(target, x ^ flip) for x in range(1 << n)]
        def query(x):
            nonlocal probes
            probes += 1
            return table[x]

        known, neg, k = signs(n, 2, table.__getitem__, rng)
        require(k <= 2*(n+1) and neg == known & flip)
        require(known & ~support(target) == 0)
        for j in range(n):
            d = sum(table[x] != table[x ^ (1 << j)] for x in range(1 << n))
            p = F(d, 1 << n)
            t = 12*n
            require(p * (1-p)**t <= F(1, t+1))
        tree, stats, calls = unate(n, 1 << n, eps, query, rng)
        require(stats.cut_mass == 0)
        bad = sum(predict(tree, x) != y for x, y in enumerate(table))
        worst = max(worst, bad)
        failures += bad > eps*(1 << n)
        points += 1 << n
        all_calls += calls
    require(probes == all_calls)
    return dict(n=n, targets=len(shapes(n)), evaluations=points,
                worst_wrong_count=worst, above_epsilon=failures, queries=all_calls)


if __name__ == "__main__":
    rng = Random(20261220)
    z, stats, _ = unate(0, 1, F(1, 2), lambda _: True, rng)
    require(z is True and stats.leaves == 1)
    print(json.dumps([coverage(n, rng) for n in range(1, 7)],
                     indent=2, sort_keys=True))
