"""Count fourfold conjugate brackets outside the local vanishing rules."""
from collections import Counter
from itertools import combinations

from one_edge_local import A, B, C, ELEMENTS, ONE, multiply, order, subgroup
from one_edge_z2 import inverse


def local_groups():
    involutions = [x for x in ELEMENTS if order(x) == 2]
    groups = set()
    for x, y in combinations(involutions, 2):
        if order(multiply(x, y)) != 4:
            continue
        groups.add(subgroup((x, y)))
        for z in involutions:
            if multiply(x, z) == multiply(z, x) and multiply(y, z) == multiply(z, y):
                groups.add(subgroup((x, y, z)))
    return groups


def group_automorphisms():
    marks = (A, B, C)
    words = {ONE: ()}
    agenda = [ONE]
    for x in agenda:
        for i, mark in enumerate(marks):
            y = multiply(x, mark)
            if y not in words:
                words[y] = words[x] + (i,)
                agenda.append(y)

    def rename(x, images):
        result = ONE
        for i in words[x]:
            result = multiply(result, images[i])
        return result

    return (
        [rename(x, (B, A, C)) for x in ELEMENTS],
        [rename(x, (multiply(A, B), B, C)) for x in ELEMENTS],
        *([multiply(t, multiply(x, t)) for x in ELEMENTS] for t in marks),
    )


def main():
    local = local_groups()
    local_pair = {(h, k) for block in local for h in block for k in block}
    commute = {
        (x, y) for x in ELEMENTS for y in ELEMENTS
        if order(multiply(x, inverse(y))) <= 2
    }
    # By the square-one pair law successive commutators are square-one and
    # each commutes with its previous endpoint. Since the first commutator
    # also commutes with d, either h or identity as k gives a zero.
    def third_vanishes(h, k):
        return (k in (ONE, h) or (h, k) in local_pair or
                ((ONE, k) in commute and (h, k) in commute))

    counts = Counter()
    candidates = set()
    for h in ELEMENTS:
        if (ONE, h) in commute:
            counts['first pair'] += 64**2
            continue
        for k in ELEMENTS:
            if k in (ONE, h) or ((ONE, k) in commute and (h, k) in commute):
                counts['third commutes'] += 64
                continue
            if (h, k) in local_pair:
                counts['local third'] += 64
                continue
            for last in ELEMENTS:
                if last == k or ((k, last) in commute and third_vanishes(h, last)):
                    counts['fourth commutes'] += 1
                    continue
                candidates.add((h,k,last))
    print('Removed by rule:', dict(counts))
    print('Remaining ordered substitutions:', len(candidates))
    auto = group_automorphisms()
    # Any conjugation on H lifts to an automorphism fixing d. Swapping the
    # first two entries then translating so the new first index is identity
    # also preserves vanishing, since the bracket of two involutions is symmetric.
    uncovered = set(candidates)
    orbit_sizes = Counter()
    graph_counts = Counter()
    while uncovered:
        seed = min(uncovered)
        queue = [seed]
        orbit = {seed}
        for h, k, last in queue:
            neighbors = [(p[h], p[k], p[last]) for p in auto]
            ih = inverse(h)
            neighbors.append((ih, multiply(k, ih), multiply(last, ih)))
            # Commuting last two arguments can be exchanged. The triple
            # consisting of their square-one values and the first bracket
            # is a quotient of the one-edge rank-three group of class 3.
            if (k, last) in commute:
                neighbors.append((h, last, k))
            for triple in neighbors:
                if triple not in orbit:
                    orbit.add(triple)
                    queue.append(triple)
        orbit_sizes[len(orbit)] += 1
        n = (ONE,) + seed
        graph_counts[sum((x,y) in commute for x,y in combinations(n,2))] += 1
        uncovered.difference_update(orbit)
    print('Surviving orbits:', orbit_sizes.total())
    print('Orbits by orbit size:', dict(sorted(orbit_sizes.items())))
    print('Surviving orbit counts by known commuting-edge count:', dict(sorted(graph_counts.items())))


if __name__ == '__main__':
    main()
