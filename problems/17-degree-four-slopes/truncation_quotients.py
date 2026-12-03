"""Classify intermediate quotients of the fourth-to-third truncation map."""
from collections import Counter
from random import Random

from truncated_quartic import DIRECTIONS, cubic_fibers, mode


def extend(space, element):
    return space | {x ^ element for x in space}


def verify():
    reps, labels, transitions = cubic_fibers()
    rng = Random(11)
    active = set()
    for character in range(64):
        values, dimension = mode(character, labels, transitions, rng)
        if character and dimension:
            assert all(dx*values[2*i+1] != dy*values[2*i]
                       for i in range(len(reps)) for dx, dy in DIRECTIONS)
            active.add(character)
    assert len(active) == 27
    spaces = {frozenset({0})}
    for character in range(1, 64):
        spaces |= {extend(space, character) for space in spaces}
    counts = Counter()
    for space in spaces:
        span = {0}
        for character in space & active:
            span = extend(span, character)
        counts[len(space).bit_length()-1, span == space] += 1
    result = [(counts[i, True], counts[i, False]) for i in range(7)]
    assert result == [(1,0),(27,36),(245,406),(763,632),(567,84),(62,1),(1,0)]
    print("Fiber dimensions 0 through 6, (admit, exclude) with assigned colors:", result)


if __name__ == '__main__':
    verify()
