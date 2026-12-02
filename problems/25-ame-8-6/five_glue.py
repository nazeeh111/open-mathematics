"""Exact logical-diagonal tests for stabilizer-column isometries."""
from collections import Counter
from itertools import combinations, product

from five_check_code import bracket, pauli


def logical_subgroups():
    stabilizer = {pauli(a, u, v) for a, u, v in product(range(8), range(2), range(2))}
    by_support = {}
    for x, z in product(range(256), repeat=2):
        if any(bracket((x, z), w) for w in stabilizer):
            continue
        logical = min((x ^ u, z ^ v) for u, v in stabilizer)
        by_support.setdefault(x | z, set()).add(logical)
    cuts = {}
    for sites in combinations(range(8), 4):
        mask = sum(1 << i for i in sites)
        cuts[mask] = frozenset(logical for support, group in by_support.items()
                               if support & ~mask == 0 for logical in group)
    return cuts


def logical_basis_groups(labels):
    groups = set()
    for a, b, c in combinations(sorted(labels - {(0, 0)}), 3):
        if bracket(a, b) or bracket(a, c) or bracket(b, c):
            continue
        group = frozenset((i * a[0] ^ j * b[0] ^ k * c[0], i * a[1] ^ j * b[1] ^ k * c[1])
                          for i, j, k in product(range(2), repeat=3))
        if len(group) == 8:
            groups.add(group)
    return groups


def whole_support_profile(group, cuts):
    forced = tuple(mask for mask, labels in cuts.items() if len(group & labels) >= 4)
    return tuple(sum(any(support & ~cut == 0 for cut in forced)
                     for support in range(1, 256) if support.bit_count() == weight)
                 for weight in range(1, 5))


def viable_partitions(number_of_bases):
    """Every used basis must be coverable by a multiplicity-3 or -6 line."""
    result = []
    for counts in product(range(1, 9), repeat=number_of_bases):
        if sum(counts) != 8 or tuple(sorted(counts)) != counts:
            continue
        possible_lines = [set(indices) for size in range(1, number_of_bases + 1)
                          for indices in combinations(range(number_of_bases), size)
                          if sum(counts[i] for i in indices) in (3, 6)]
        if set().union(*possible_lines) == set(range(number_of_bases)):
            result.append(counts)
    return result


def main():
    cuts = logical_subgroups()
    labels = set().union(*cuts.values())
    bases = logical_basis_groups(labels)
    assert len(labels) == 64 and len(bases) == 135
    cut_basis = set(cuts.values()) & bases
    assert len(cut_basis) == 7
    assert viable_partitions(1) == viable_partitions(2) == []
    assert viable_partitions(3) == [(1, 2, 5), (2, 2, 4)]
    print("Three-basis multiplicity possibilities", viable_partitions(3))
    for name, groups in (("all", bases), ("abelian physical cuts", cut_basis)):
        profiles = Counter(whole_support_profile(group, cuts) for group in groups)
        print(name, sorted(profiles.items()))
        if name == "all":
            assert profiles == {(0, 0, 0, 0): 22, (8, 12, 8, 2): 14,
                                (8, 22, 19, 6): 56, (8, 24, 24, 8): 42,
                                (8, 28, 56, 14): 1}
        else:
            assert profiles == {(8, 12, 8, 2): 7}


if __name__ == "__main__":
    main()
