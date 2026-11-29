"""Exact maximum packing via a weighted finite-state frontier.

For normalized short span h and binary input length L, time and space are
polynomial in (h + 1)**h and L. The state space grows rapidly with h.
"""

from math import gcd


def _transitions(profile, orientations):
    """Return destination profiles and the most tile starts for each."""
    destinations = {}
    pending = [(0, 0, profile)]
    while pending:
        row, started, choices = pending.pop()
        if row == len(choices):
            destination = tuple(max(0, length - 1) for length in choices)
            destinations[destination] = max(destinations.get(destination, 0), started)
            continue
        pending.append((row + 1, started, choices))
        if choices[row]:
            continue
        for width, height in orientations:
            end = row + height
            if end <= len(choices) and not any(choices[row:end]):
                occupied = choices[:row] + (width,) * height + choices[end:]
                pending.append((end, started + 1, occupied))

    return destinations


def _compose(first, second):
    """Compose max-plus maps, omitting unreachable endpoints."""
    for middle, left_score in first.items():
        for target, right_score in second[middle].items():
            yield target, left_score + right_score


def _maxima(paths):
    scores = {}
    for target, score in paths:
        scores[target] = max(scores.get(target, 0), score)
    return scores


def frontier_maximum(A: int, B: int, a: int, b: int) -> int:
    """Return the maximum number of a-by-b tiles in an A-by-B pallet."""
    if min(A, B, a, b) <= 0:
        raise ValueError("all dimensions must be positive integers")

    divisor = gcd(a, b)
    width = max(A, B) // divisor
    height = min(A, B) // divisor
    a, b = a // divisor, b // divisor
    orientations = tuple(
        (w, h) for w, h in sorted({(a, b), (b, a)}) if w <= width and h <= height
    )
    if not orientations:
        return 0
    if len(orientations) == 1:
        w, h = orientations[0]
        return (width // w) * (height // h)

    # When both orientations fit, each longitudinal residual is <= height.
    # Build only profiles reachable from the empty frontier.
    empty = (0,) * height
    profiles = [empty]
    discovered = {empty}
    power = {}
    for profile in profiles:
        destinations = _transitions(profile, orientations)
        power[profile] = destinations
        for destination in destinations:
            if destination not in discovered:
                discovered.add(destination)
                profiles.append(destination)

    scores = {empty: 0}
    remaining = width
    while remaining:
        if remaining & 1:
            scores = _maxima(_compose(scores, power))
        remaining >>= 1
        if remaining:
            power = {
                source: _maxima(_compose(destinations, power))
                for source, destinations in power.items()
            }
    return scores[empty]
