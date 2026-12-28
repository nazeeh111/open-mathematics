"""Checks of the ordered pivot lemma and nonlinear graph partitions.

All numbers represent bit strings in little-endian order.
"""
from itertools import product


def check(ok, explanation):
    if not ok:
        raise ValueError(explanation)


def elimination(cols, order):
    """For a pivot vector v, basis[v] is the unique representing mask."""
    basis = {0: 0}
    pivots = []
    for i in order:
        c = cols[i]
        if c not in basis:
            pivots.append(i)
            basis.update({y ^ c: w | (1 << i) for y, w in list(basis.items())})
    return pivots, basis


def ordered():
    # Primary/choices, late signals, early signals, then default label.
    groups = (0, 0, 1, 1, 2, 2, 3)
    n = len(groups)
    order = range(n)
    xs = range(1 << n)
    blind = good = total = altered = reverse = zero = failures = 0
    ranks = [0]*3
    example = None
    for cols in product(range(4), repeat=n):
        # Every 2-by-7 binary matrix, including repetitions and zero rows.
        syndromes = [0]
        for c in cols:
            syndromes += [a ^ c for a in syndromes]
        pivots, basis = elimination(cols, order)
        rank = len(pivots)
        ranks[rank] += 1
        check(set(syndromes) == set(basis) and len(basis) == 1 << rank, "basis size")
        check(all(syndromes[w] == c for c, w in basis.items()), "representation")
        for i in order:
            if i in pivots:
                continue
            w = basis[cols[i]]
            check(w < (1 << i), "later pivot used")
            altered += w != 0
        # Compare two edits. Each recomputes every pivot. The first
        # does only the early bucket. The second also forces all free
        # primary bits and late signals. These cells have all RHSs.
        free = 127 ^ sum(1 << i for i in pivots)
        full, part = free & 63, free & 48
        check(full & part == part, "partial edit")
        for x in xs:
            a = x | part
            a ^= basis[syndromes[x ^ a]]
            b = x | full
            b ^= basis[syndromes[x ^ b]]
            check(syndromes[a] == syndromes[b] == syndromes[x], "left affine part")
            check((a ^ b) & 48 == 0, "prefix changed")
            good += 1
        total += 1
        # Recompute the same edits in the opposite order on every input.
        rev, other = elimination(cols, reversed(order))
        free_r = 127 ^ sum(1 << i for i in rev)
        failed = 0
        for x in xs:
            a = x | (free_r & 48)
            b = x | (free_r & 63)
            a ^= other[syndromes[x ^ a]]
            b ^= other[syndromes[x ^ b]]
            check(syndromes[a] == syndromes[b] == syndromes[x], "reversed parity")
            if (a ^ b) & 48:
                failed += 1
                zero += x == 0
                if cols == (0, 0, 1, 1, 0, 1, 0) and x == 4:
                    example = dict(columns=list(cols), pivots=rev, x=x, partial=a, full=b)
        reverse += failed > 0
        failures += failed
        blind += any(groups[i] == 2 for i in pivots)
    check(total == 4**n and reverse and altered and blind, "order controls")
    check((zero, reverse) == (6912, 12195), "reversed matrices")
    check(example and (example["partial"], example["full"]) == (20, 63), "witness")
    return dict(matrices=total, ranks=ranks, nonzero_corrections=altered,
                input_checks=good, reverse_at_zero=zero, reverse_any_input=reverse,
                reverse_bad_inputs=failures, example=example)


def graph_parts():
    # Independent countercheck of the arbitrary-map fiber estimate.
    # Each part is the graph of a function of three free bits. Its
    # complementary graph is the second part. Force two free bits.
    hist = {}
    moved = 0
    nonlin = correlated = 0
    for fn in range(256):
        def part(x):
            return (x >> 3) ^ (fn >> (x & 7) & 1)
        def edit(x):
            low = x & 7 | 3
            return low | ((part(x) ^ (fn >> low & 1)) << 3)
        # Möbius criterion for an affine Boolean function.
        nonlin += any(((fn >> (x ^ y)) ^ (fn >> x) ^ (fn >> y) ^ fn) & 1
                      for x in range(8) for y in range(8))
        multiplicity = [0]*16
        for x in range(16):
            y = edit(x)
            check(part(x) == part(y) and y & 3 == 3, "partition image")
            multiplicity[y] += 1
            moved += ((x ^ y) >> 3)
        correlated += all(edit(x) >> 3 for x in range(16) if not part(x))
        mx = max(multiplicity)
        check(mx == 4 and sum(v > 0 for v in multiplicity) == 4, "fiber count")
        hist[mx] = hist.get(mx, 0) + 1
    check(nonlin == 240 and 0 < correlated < 256 and moved, "correlation control")
    # A tagged register, indexed before activation, with unequal term lengths.
    # The guard is the first bit, z is the sign. Accepted off-guard terms
    # require raw patterns 00* or 100. Width u=4, guard width one.
    reservations = (0, 0, 1, None, None, None, None, None)
    counts = []
    for active in range(4):
        total = 0
        for z, guard, raw, reg in product(range(2), range(2), range(8), range(8)):
            term = 0 if raw < 2 else (1 if raw == 4 else None)
            index = reservations[reg] if z and guard else (term if not (z or guard) else None)
            y = z ^ int(index is not None and bool(active >> index & 1))
            total += y
        counts.append(total)
    check(counts == [128]*4, "guard compensation")
    check(nonlin == 240 and sum(hist.values()) == 256, "map classes")
    return dict(maps=sum(hist.values()), nonlinear=nonlin, moved_pivots=moved,
                forced_guard_maps=correlated, max_fiber=max(hist), guard_ones=counts)


def run():
    return dict(priority=ordered(), arbitrary=graph_parts())


if __name__ == "__main__":
    print(run())
