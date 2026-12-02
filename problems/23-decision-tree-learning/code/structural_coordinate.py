"""Sample a coordinate from clipped noisy-influence estimates on the uniform cube."""
from fractions import Fraction
from math import ceil


def cutoff(leaves, error):
    if leaves < 1 or not 0 < error <= Fraction(1, 2):
        raise ValueError("positive leaf budget and error in (0, 1/2] required")
    threshold = Fraction(16 * leaves) / error
    integer_ceiling = ceil(threshold)
    return (integer_ceiling - 1).bit_length()


def select_coordinate(label, dimension, leaves, error, rng, pairs=None):
    """label maps an integer bit mask to a Boolean; rng supports randrange.

    An explicit pairs argument is for experiments. The default uses the
    simultaneous Hoeffding bound in the paper.
    """
    if dimension < 1:
        raise ValueError("positive dimension required")
    depth = cutoff(leaves, error)
    if pairs is None:
        inverse_tolerance = Fraction(16 * dimension) / error
        pairs = ceil(2 * inverse_tolerance**2 * (8 * dimension).bit_length())
    if pairs < 1:
        raise ValueError("at least one pair required")
    scores = [0] * dimension
    for _ in range(pairs):
        x = rng.randrange(1 << dimension)
        y = x
        for i in range(dimension):
            if rng.randrange(4 * depth) == 0:
                y ^= 1 << i
        bx, by = int(label(x)), int(label(y))
        for i in range(dimension):
            flip = 1 << i
            scores[i] += (bx - int(label(x ^ flip))) * (by - int(label(y ^ flip)))
    total = sum(max(0, score) for score in scores)
    if not total:
        return rng.randrange(dimension)
    ticket = rng.randrange(total)
    for i, score in enumerate(scores):
        ticket -= max(0, score)
        if ticket < 0:
            return i
    raise AssertionError("weighted draw exceeded total")
