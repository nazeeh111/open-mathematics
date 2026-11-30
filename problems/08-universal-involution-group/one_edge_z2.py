"""Coverage of the two-conjugator centrality test in the marked UT4 triple."""
import argparse
from collections import Counter
from itertools import combinations

from one_edge_local import A, C, ELEMENTS, ONE, Z, multiply, order, parity, square, subgroup


def inverse(x):
    return multiply(x, square(x))


def comm(x, y):
    return multiply(multiply(inverse(x), inverse(y)), multiply(x, y))


def derived(members):
    return subgroup({comm(x, y) for x, y in combinations(members, 2)})


def frattini(members):
    return subgroup({square(x) for x in members} | derived(members))


def tables():
    involutions = [x for x in ELEMENTS if order(x) == 2]
    local = {}
    dihedral = set()
    for u, v in combinations(involutions, 2):
        if order(multiply(u, v)) != 4:
            continue
        dihedral.add(subgroup((u, v)))
        for w in involutions:
            if comm(u, w) == comm(v, w) == ONE:
                candidate = subgroup((u, v, w))
                if Z in candidate:
                    r = multiply(u, v)
                    powers = [ONE, r, square(r), inverse(r)]
                    dihedral_words = powers + [multiply(t, u) for t in powers]
                    local.setdefault(candidate, dihedral_words + [
                        multiply(w, t) for t in dihedral_words
                    ])

    cosets = {frozenset(multiply(t, x) for t in group)
              for group in dihedral for x in ELEMENTS}
    h = multiply(C, A)
    covered = set().union(*(group for group in local if h in group))
    return h, covered, local, cosets


def direct_seeds(h):
    return {
        k for k in ELEMENTS
        if (not k & C or order(k) <= 2) and order(multiply(k, inverse(h))) <= 2
    }


def output_charts():
    h, covered, local, _ = tables()
    charts = set()
    for members, labels in local.items():
        if len(members) != 16:
            continue
        remaining = set(ELEMENTS)
        while remaining:
            x = min(remaining)
            chart = tuple(multiply(t, x) for t in labels)
            charts.add(chart)
            remaining.difference_update(chart)
    assert len(charts) == 60
    print('EdgeChartSeeds :=', [k + 1 for k in sorted(covered | direct_seeds(h))], ';;')
    print('EdgeCharts :=', [[k + 1 for k in row] for row in sorted(charts)], ';;')


def main():
    h, covered, local, cosets = tables()
    counts = Counter()
    subgroup_types = Counter()
    extra = direct_seeds(h)
    for k in set(ELEMENTS) - covered:
        members = subgroup((Z, h, k))
        member_involutions = {x for x in members if order(x) <= 2}
        generated_by_involutions = subgroup(member_involutions)
        center_size = sum(all(comm(x, y) == ONE for y in members) for x in members)
        assert h not in generated_by_involutions
        if len(members) == 16:
            assert len(generated_by_involutions) == 8 and generated_by_involutions == member_involutions
        else:
            assert len(members) == 32 and generated_by_involutions in local
        subgroup_types[(len(members), len(derived(members)), len(frattini(members)),
                        center_size, len(generated_by_involutions), k in extra)] += 1
        counts[(len(members), len(derived(members)), Z in frattini(members),
                order(k), comm(h, k) == ONE, order(multiply(k, inverse(h))))] += 1
    print('Test h=ca, covered:', len(covered))
    print('Columns: subgroup size, derived size, z in Frattini, order(k), [h,k]=1, order(kh^-1)')
    for details, count in sorted(counts.items()):
        print(*details, count)
    uncovered_parity = Counter((parity(k), order(k)) for k in set(ELEMENTS) - covered)
    print('Uncovered by parity and order:', dict(sorted(uncovered_parity.items())))
    print('Structure columns: order, derived, Frattini, center, involution-generated, extra seed')
    for details, count in sorted(subgroup_types.items()):
        print(*details, count)
    covered.update(extra)
    print('After commuting with both first operands:', len(covered))
    while True:
        new = set().union(*(coset for coset in cosets if len(coset - covered) == 1))
        if new <= covered:
            break
        covered.update(new)
        print('After seven-of-eight:', len(covered))
    print('Final covered:', len(covered), 'missing:', sorted(set(ELEMENTS) - covered))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--charts', action='store_true')
    if parser.parse_args().charts:
        output_charts()
    else:
        main()
