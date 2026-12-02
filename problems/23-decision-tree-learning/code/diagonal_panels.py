"""Acquire labeled panels for the common-tree consistency guarantee."""
from dataclasses import dataclass
from fractions import Fraction
import random


def ceil_log2(value):
    """Ceiling of the binary logarithm for a rational value at least one."""
    value = Fraction(value)
    if value < 1:
        raise ValueError("expected a ratio of at least one")
    exponent = value.numerator.bit_length() - value.denominator.bit_length()
    return exponent + (value.numerator > value.denominator << exponent)


def panel_point(panel, latent):
    return sum((((latent >> color) & 1) ^ sign) << i
               for i, (color, sign) in enumerate(panel))


@dataclass(frozen=True)
class PanelTable:
    coordinates: tuple
    labels: tuple

    def agrees(self, hypothesis):
        return all(hypothesis(panel_point(self.coordinates, z)) == label
                   for z, label in enumerate(self.labels))


def acquire(n, target_leaves, hypothesis_leaves, epsilon, failure, oracle, rng=None):
    """Yield full labeled tables. A caller must fit the same tree to all of them.

    The polynomial sample bound uses 3**width instead of exp(width) so the
    count can be computed with integer arithmetic. No search procedure for
    fitting that shared tree is assumed here.
    """
    if n < 1 or min(target_leaves, hypothesis_leaves) < 1:
        raise ValueError("positive dimensions and leaf budgets required")
    if not 0 < epsilon < 1 or not 0 < failure < 1:
        raise ValueError("accuracy and failure must be between zero and one")
    rng = random.Random() if rng is None else rng
    ratio = Fraction(target_leaves * hypothesis_leaves) / Fraction(epsilon)
    width = min(n, ceil_log2(ratio))
    if width == n:
        coords = tuple((i, 0) for i in range(n))
        yield PanelTable(coords, tuple(oracle(x) for x in range(1 << n)))
        return

    count = 3**width * (width * ceil_log2(n) + ceil_log2(1 / Fraction(failure)))
    for _ in range(count):
        coords = tuple((rng.randrange(width), rng.randrange(2)) for _ in range(n))
        labels = tuple(oracle(panel_point(coords, z)) for z in range(1 << width))
        yield PanelTable(coords, labels)
