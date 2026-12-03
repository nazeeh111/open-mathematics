"""Polynomial padding for simultaneous dimension- and accuracy-dependent promises."""

from dataclasses import dataclass
from fractions import Fraction
from math import ceil, log
import random

from depth_two import decode_guards, guarded_oracle, _points


@dataclass(frozen=True)
class Padding:
    payload: int
    base: int
    guards: int
    accuracy: Fraction

    @property
    def dimension(self):
        return self.base + self.guards

    def lift(self, oracle):
        mask = (1 << self.payload) - 1
        return guarded_oracle(lambda x: oracle(x & mask), self.base, self.guards)

    def decode(self, hypothesis, rng):
        dummy_bits = self.base - self.payload
        fixed = rng.getrandbits(dummy_bits) | (((1 << self.guards) - 1) << dummy_bits)
        return decode_guards(hypothesis, self.payload, fixed)


def make_padding(n, epsilon, a, b, t):
    """Target excess ≤ min(N^-a, accuracy^(1-1/b), accuracy*N^(1/t))."""
    if n < 1 or not 0 < epsilon <= 1 or any(
        not isinstance(v, int) or v < 1 for v in (a, b, t)
    ):
        raise ValueError("expected positive dimension and exponents, 0 < epsilon <= 1")
    local = Fraction(epsilon) / 16
    base = max(n, ceil((n / local)**t))
    guards = 1
    while ((1 << guards) < n * (base + guards)**a or
           (1 << guards) * local**(b - 1) < n**b):
        guards += 1
    return Padding(n, base, guards, local / (1 << guards))


def learn_via_padding(oracle, n, leaves, epsilon, a, b, t, learner, *, rng=None):
    """learner(lifted_oracle, N, S, accuracy) succeeds independently with prob. 2/3."""
    padding = make_padding(n, epsilon, a, b, t)
    rng = random.Random() if rng is None else rng
    lifted = padding.lift(oracle)
    candidates = []
    for _ in range(4):
        h = learner(lifted, padding.dimension, leaves + padding.guards, padding.accuracy)
        candidates.append(padding.decode(h, rng))
    budget = ceil(log(128) / (2 * (epsilon / 8)**2))
    errors = [0] * len(candidates)
    for x in _points(n, (1 << n) - 1, 0, budget, rng):
        y = oracle(x)
        for i, h in enumerate(candidates):
            errors[i] += h(x) != y
    return candidates[min(range(len(errors)), key=errors.__getitem__)]
