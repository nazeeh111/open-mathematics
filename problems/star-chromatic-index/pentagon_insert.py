"""Finite insertion check for one close pair of terminals in a star five-coloring.

Number the terminals X,Y,Z and each terminal's two old flanks 0,1 in
increasing order of their old colors. The far ends of flanks at X and Y
may be joined by bridges forming a matching. Z is at distance at least
four from X and Y. An empty matching covers three well-separated sites.
Underfull local lists may be padded. We allow every proper local list
and hence also include some lists excluded by the old star condition.

Run with Python 3.10+ and no dependencies.
"""

from itertools import combinations, permutations, product
from typing import NamedTuple


COLORS = frozenset(range(5))


class Site(NamedTuple):
    flanks: tuple[int, int]
    # For each flank, colors of the two other edges at its far end.
    far: tuple[tuple[int, int], tuple[int, int]]


class Choice(NamedTuple):
    retained: int  # Old color on the retained flank. Erase the other to 5.
    spoke: int


def sites():
    for a, b in combinations(sorted(COLORS), 2):
        for left, right in product(combinations(sorted(COLORS - {a}), 2),
                                   combinations(sorted(COLORS - {b}), 2)):
            yield Site((a, b), (left, right))


def rename(site, perm):
    branches = sorted((perm[color], tuple(sorted(perm[d] for d in far)))
                      for color, far in zip(site.flanks, site.far))
    return Site(tuple(color for color, _ in branches),
                tuple(far for _, far in branches))


def choices(site):
    return [Choice(color, spoke)
            for color, far in zip(site.flanks, site.far)
            for spoke in sorted(COLORS - {color, *far})]


def compatible(left, right):
    return (left.spoke != right.spoke and
            (left.retained != right.spoke or right.retained != left.spoke))


def can_transfer(edited, untouched):
    """Third site gets spoke 5 and must be at distance >=4 from edited.

    At untouched choose an old spoke outside both first-level palettes
    and both of its far lists. A different old spoke outside both palettes
    is available at edited, where all its second-level copies transfer to 5.
    """
    common = COLORS.difference(edited.flanks, untouched.flanks)
    return len(common) >= 2 and bool(common.difference(*untouched.far))


def matchings():
    # Each (i,j) is a bridge between far ends of X's flank i and Y's flank j.
    yield ()
    for pair in product(range(2), repeat=2):
        yield (pair,)
    yield ((0, 0), (1, 1))
    yield ((0, 1), (1, 0))


def bridge_colorings(x, y, matching):
    palettes = [sorted(set(x.far[i]).intersection(y.far[j])) for i, j in matching]
    for colors in product(*palettes):
        yield tuple((i, j, d) for (i, j), d in zip(matching, colors))


def verify():
    all_sites = list(sites())
    orbits = {min(rename(x, perm) for perm in permutations(range(5)))
              for x in all_sites}
    assert (len(all_sites), len(orbits)) == (360, 6)
    options = {site: choices(site) for site in all_sites}
    all_thirds = (1 << len(all_sites)) - 1
    pairs = [Choice(*pair) for pair in permutations(range(5), 2)]
    # Bit k records whether site Z of index k has a compatible third choice.
    third_masks = {
        (left, right): sum(1 << k for k, z in enumerate(all_sites)
                           if any(compatible(left, c) and compatible(right, c)
                                  for c in options[z]))
        for left, right in product(pairs, repeat=2) if compatible(left, right)
    }
    nonempty_cases = strict_misses = relaxed_misses = 0
    for x, y in product(sorted(orbits), all_sites):
        # With fresh spoke at Z either of the close pair may be edited.
        if can_transfer(x, y) or can_transfer(y, x):
            continue
        # With fresh spoke at X or Y the safe choice of editing site is Z.
        transfer_mask = sum(1 << k for k, z in enumerate(all_sites)
                            if can_transfer(z, x) or can_transfer(z, y))
        for matching in matchings():
            for bridges in bridge_colorings(x, y, matching):
                strict = relaxed = transfer_mask
                for left, right in product(options[x], options[y]):
                    if not compatible(left, right):
                        continue
                    # An erased pair can alternate through a common bridge.
                    # The fourth edge would have to repeat the bridge color
                    # on a retained flank or a spoke at X or Y.
                    linked = {d for i, j, d in bridges
                              if left.retained != x.flanks[i]
                              and right.retained != y.flanks[j]}
                    possible = third_masks[left, right]
                    if not linked:
                        strict |= possible
                    if linked.isdisjoint((*left, *right)):
                        relaxed |= possible
                if matching:
                    nonempty_cases += len(all_sites)
                    strict_misses += (all_thirds ^ strict).bit_count()
                if relaxed != all_thirds:
                    missing = all_thirds ^ relaxed
                    first = (missing & -missing).bit_length() - 1
                    raise AssertionError((x, y, all_sites[first], bridges))
                relaxed_misses += (all_thirds ^ relaxed).bit_count()
    print(f"Signatures: {len(all_sites)}; first-site orbits: {len(orbits)}")
    print(f"Nonempty matching cases after first pair transfer test: {nonempty_cases}")
    print(f"Misses with strict erased-pair rule (nonempty matchings): {strict_misses}")
    print(f"Misses with bridge color rule (including empty matching): {relaxed_misses}")
    assert (nonempty_cases, strict_misses, relaxed_misses) == (1733760, 8, 0)


if __name__ == "__main__":
    verify()
