"""Check elementary right translations of the finite averaging distribution."""

from collections import Counter
from fractions import Fraction
from itertools import product


def compose(left, right):
    shift, scale = left
    other_shift, other_scale = right
    return shift + scale * other_shift, scale * other_scale


def check(scale, radius=2):
    """Exercise one scale and one translation, including colliding states."""
    values = tuple(range(-radius, radius + 1))
    distribution = Counter()
    translated = Counter()
    dilated = Counter()
    for coefficients in product(values, repeat=len(values)):
        displacement = sum(c * scale**w for w, c in zip(values, coefficients))
        for cursor in values:
            frame = (displacement, scale**cursor)
            distribution[frame] += 1
            moved = compose(frame, (1, 1))
            stretched = compose(frame, (0, scale))
            translated[moved] += 1
            dilated[stretched] += 1
            if coefficients[cursor + radius] < radius:
                changed = list(coefficients)
                changed[cursor + radius] += 1
                new_shift = sum(c * scale**w for w, c in zip(values, changed))
                assert moved == (new_shift, scale**cursor)
            if cursor < radius:
                assert stretched == (displacement, scale ** (cursor + 1))
    total = len(values) ** (len(values) + 1)
    masses = []
    for updated in (translated, dilated):
        common = Fraction(sum((distribution & updated).values()), total)
        assert 1 - common <= Fraction(1, len(values))
        masses.append(common)
    return len(distribution), masses


if __name__ == "__main__":
    for scale in (Fraction(2), Fraction(1)):
        size, masses = check(scale)
        print(f"Scale {scale}: support {size}, common masses {masses[0]} and {masses[1]}")
