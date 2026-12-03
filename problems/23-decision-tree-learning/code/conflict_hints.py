"""Find an inexpensive approximate certificate at a supplied anchor using MQs."""
from fractions import Fraction
from math import ceil


def shrink_conflict(query, anchor, label, difference):
    """Shrink a known opposite witness until no single deletion remains opposite."""
    while True:
        start = difference
        candidates = difference
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            if query(anchor ^ (difference ^ bit)) != label:
                difference ^= bit
        if difference == start:
            return difference


def greedy_cover(conflicts, costs):
    """Weighted greedy hitting set; break exact ratio ties by coordinate index."""
    if any(type(cost) is not int or cost <= 0 for cost in costs):
        raise ValueError("coordinate costs must be positive integers")
    remaining = set(conflicts)
    if any(mask <= 0 or mask.bit_length() > len(costs) for mask in remaining):
        raise ValueError("conflicts must be nonempty coordinate masks")
    chosen = 0
    while remaining:
        counts = [0] * len(costs)
        for conflict in remaining:
            bits = conflict
            while bits:
                bit = bits & -bits
                bits ^= bit
                counts[bit.bit_length() - 1] += 1
        best, gain = 0, 0
        for i, count in enumerate(counts):
            if count * costs[best] > gain * costs[i]:
                best, gain = i, count
        bit = 1 << best
        chosen |= bit
        remaining = {conflict for conflict in remaining if not conflict & bit}
    return chosen


def conflict_certificate(query, dimension, anchor, s, eta, beta, *, rng, costs=None,
                         exact_small=True):
    """Return a mask of anchor literals of conditional error at most eta with prob. 1-beta.

    On the promise of at most s leaves, each opposite leaf supplies at most
    one single-deletion-minimal conflict. The anchor leaf supplies none.
    A cover hitting s-1 observed conflicts therefore certifies exactly. At
    any earlier termination the cost is at most H_(s-1) times optimum
    weighted fractional exact certificate cost (zero if no conflicts have been observed).
    """
    if dimension < 0 or anchor < 0 or anchor.bit_length() > dimension or s < 1:
        raise ValueError("invalid dimension, anchor or leaf bound")
    if not 0 < eta < 1 or not 0 < beta < 1:
        raise ValueError("eta and beta must lie strictly between zero and one")
    costs = (1,) * dimension if costs is None else tuple(costs)
    if len(costs) != dimension or any(type(c) is not int or c <= 0 for c in costs):
        raise ValueError("one positive integer cost is required per coordinate")
    # B >= ln(s/beta)/eta; ceil(log2(s/beta)) is a convenient safe bound.
    samples = ceil((ceil(s / Fraction(beta)) - 1).bit_length() / Fraction(eta))
    full = (1 << dimension) - 1
    fixed = 0
    conflicts = []
    label = query(anchor)
    while len(conflicts) < s-1 and fixed != full:
        free = full ^ fixed
        if exact_small and 1 << free.bit_count() <= samples:
            differences = _submasks(free)
        else:
            differences = (rng.getrandbits(dimension) & free for _ in range(samples))
        for difference in differences:
            if query(anchor ^ difference) != label:
                conflicts.append(shrink_conflict(query, anchor, label, difference))
                fixed = greedy_cover(conflicts, costs)
                break
        else:
            return fixed
    return fixed


def _submasks(free):
    difference = free
    while difference:
        yield difference
        difference = (difference - 1) & free
