"""Orbits in the logical rows of a partially known monotone function."""
from itertools import combinations

from budget import bits, demand, gap, prices, realize, separator


def classes(rows, parts):
    """Close a list under every symmetry of any witnessing pivot section.

    A missing image of a prime that is covered only by a smaller prime
    or by an opposite row cannot be such a symmetry. An uncovered image
    supplies a counterexample, without knowing which symmetry is real.
    """
    slots = sum(p.area & -p.area for p in parts)
    block = {i: i for i in bits(slots)}
    present = tuple(set(s) for s in rows)
    for i, j in combinations(block, 2):
        keep = True
        for b, side in enumerate(rows):
            for r in side:
                if bool(i & r) == bool(j & r):
                    continue
                z = r ^ i ^ j
                if z in present[b]:
                    continue
                keep = False
                # Even when this pair is already known to fail, look for
                # the missing prime on every other image of either sign.
                if not any(q & z == q for q in side) and not any(
                        not q & z for q in rows[1-b]):
                    return None, realize(parts, z if b else slots ^ z)
        if keep:
            block[i] |= j
            block[j] |= i
    groups = tuple(sorted(set(block.values())))
    demand(sum(groups) == slots and all(block[i] == c for c in groups for i in bits(c)),
           "logical orbit partition")
    return groups, None


def grids(free, cap):
    """Canonical count representatives with bounded interior product."""
    stack = [(0, 0, 0, 1)]
    while stack:
        depth, low, high, product = stack.pop()
        if depth == len(free):
            yield low, high
            continue
        c = free[depth]
        stack.append((depth+1, low, high | c, product))
        m = c.bit_count()
        if m > 1 and product*m <= cap:
            ones = 0
            for j in bits(c):
                ones |= j
                if ones != c:
                    stack.append((depth+1, low | (c ^ ones), high | ones, product*m))
        stack.append((depth+1, low | c, high, product))


def resolve(rows, parts, limit, stats):
    """Either certify totality or return a point in the gap of this node."""
    groups, missing = classes(rows, parts)
    if missing is not None:
        stats["orbit_gaps"] += 1
        return None, missing
    w = prices(parts, groups)
    free = tuple(c for c, price in w if not price)
    # Each pattern has multiplicity at most the total number of listed rows.
    m = max((c.bit_count() for c in free), default=1)
    cap = m * sum(map(len, rows))**2
    stats["symmetric_nodes"] += int(len(groups) < len(parts))
    stats["merged_slots"] += len(parts)-len(groups)
    stats["free_classes"] += len(free)
    for pins in grids(free, cap):
        stats["slices"] += 1
        trial = separator(rows, parts, limit, stats, groups, pins)
        demand(trial is not None, "no separator within the path budget")
        point = gap(trial, rows, parts, stats, pins)
        if point is not None:
            stats["grid_gaps"] += 1
            return None, point
    return groups, None
