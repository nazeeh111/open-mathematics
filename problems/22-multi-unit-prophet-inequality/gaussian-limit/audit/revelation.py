"""Exact failures of block comparison if increments may be hidden."""
from fractions import Fraction as Q
from itertools import product


def check(a, b, target):
    # Unit of time is half a horizon. At the midpoint the controller
    # either sees the first sign or has trivial information. In the
    # second case, the pooled mean forces the average action to zero.
    outcomes = list(product([-1, 1], repeat=2))
    gross = [a * x + b * y for x, y in outcomes]
    after = [s - a * x for s, (x, _) in zip(gross, outcomes)]
    pooled = [0] * len(outcomes) + [2 * a * x for x, _ in outcomes]
    def avg(values):
        return Q(sum(values), len(values))
    def call(values, q):
        return avg([max(t - q, 0) for t in values])
    if avg(pooled) != avg(target):
        raise ArithmeticError('mean')
    for q in set(target + pooled):
        if call(pooled, q) > call(target, q):
            raise ArithmeticError('convex order')
    delayed, revealed = call(gross, 0), call(after, 0)
    if not delayed == a / Q(2) > revealed == b / Q(2):
        raise ArithmeticError('sign')
    print('Increments', a, b, 'delayed value', delayed,
          'observed upper bound', revealed)


if __name__ == '__main__':
    check(1, Q(1, 4), [-2, 2])
    check(2, 1, [-4, 0, 0, 4])
