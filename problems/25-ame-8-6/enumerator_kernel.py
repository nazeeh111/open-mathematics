"""Exact necessary equalities from the two-copy PPT kernel on three copies."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb

from enumerator_three import D, GROUP, N, fixed_moment, inventories, multiply

AB = (1, 0, 2)
AC = (2, 1, 0)
AC_AB = multiply(AC, AB)


def kernel_rows(orbits, unknown):
    # Transpose copy C. Q_E is the projector with exactly E occupied AC Bell
    # factors, and Q_E annihilates the partially transposed three-copy state.
    # Test the vanishing Q_E moment against products of AB swaps on T.
    for occupied in range(4, N):
        for overlap in range(occupied + 1):
            for outside in range(N - occupied + 1):
                coefficients = Counter()
                for i, j in product(range(outside + 1), range(N - occupied - outside + 1)):
                    count = {
                        GROUP[0]: N - occupied - outside - j,
                        AB: outside - i,
                        AC: occupied - overlap + j,
                        AC_AB: overlap + i,
                    }
                    rep = orbits[tuple(count.get(g, 0) for g in GROUP)]
                    weight = Fraction((-1)**(i+j) * comb(outside, i)
                                      * comb(N - occupied - outside, j), D**(occupied+i+j))
                    if fixed_moment(rep) is None:
                        coefficients[rep] += weight
                    else:
                        coefficients["constant"] += weight * fixed_moment(rep)
                yield [Fraction(coefficients[key]) for key in unknown + ["constant"]]



def diagram(g, upper, lower):
    """Edges of the copy-C partially transposed permutation."""
    edges = []
    for col, row in enumerate(g):
        left = (upper if row != 2 else lower, row)
        right = (lower if col != 2 else upper, col)
        edges.append((left, right))
    return edges


def left_bell(g):
    """Return exponent e and h with PT(Phi_AC PT(P_g)) = D**e P_h."""
    edges = diagram(AC, 0, 1) + diagram(g, 1, 2)
    components = [{left, right} for left, right in edges]
    while True:
        pair = next(((i, j) for i in range(len(components))
                     for j in range(i) if components[i] & components[j]), None)
        if pair is None:
            break
        i, j = pair
        components[j] |= components.pop(i)
    h = [None] * 3
    exponent = -1
    for component in components:
        outer = [(layer if index != 2 else 2-layer, index)
                 for layer, index in component if layer != 1]
        if not outer:
            exponent += 1
            continue
        (top, output), (bottom, source) = sorted(outer)
        assert top == 0 and bottom == 2
        h[source] = output
    assert tuple(h) in GROUP
    return exponent, GROUP.index(tuple(h))


def all_kernel_rows(orbits, unknown):
    """Test Q_E against arbitrary sitewise partial-transposed permutations."""
    transforms = tuple(left_bell(g) for g in GROUP)
    for occupied in range(4, N):
        for inside in inventories(occupied):
            base = [0] * 6
            exponent_inside = 0
            for n, (e, target) in zip(inside, transforms):
                base[target] += n
                exponent_inside += n * e
            for outside in inventories(N-occupied):
                coefficients = Counter()
                for hits in product(*(range(n+1) for n in outside)):
                    counts = [a+b-h for a, b, h in zip(base, outside, hits)]
                    sign = (-1)**sum(hits)
                    exponent = exponent_inside
                    for outside_count, hit, (e, target) in zip(outside, hits, transforms):
                        counts[target] += hit
                        sign *= comb(outside_count, hit)
                        exponent += hit * e
                    rep = orbits[tuple(counts)]
                    weight = sign * Fraction(D)**exponent
                    fixed = fixed_moment(rep)
                    if fixed is None:
                        coefficients[rep] += weight
                    else:
                        coefficients["constant"] += weight * fixed
                yield [Fraction(coefficients[key]) for key in unknown + ["constant"]]


def rref(rows, columns):
    rows = [row[:] for row in rows if any(row)]
    rank = 0
    for col in range(columns):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        rows[rank] = [x / rows[rank][col] for x in rows[rank]]
        for i, row in enumerate(rows):
            if i != rank and row[col]:
                rows[i] = [a - row[col] * b for a, b in zip(row, rows[rank])]
        rank += 1
    return [row for row in rows if any(row)]


if __name__ == "__main__":
    from enumerator_three import orbit_map

    orbits = orbit_map()
    unknown = sorted(rep for rep in set(orbits.values()) if fixed_moment(rep) is None)
    swap_rows = list(kernel_rows(orbits, unknown))
    assert not any(any(row) for row in swap_rows)
    rows = list(all_kernel_rows(orbits, unknown))
    print("unknown inventories:", unknown)
    print("kernel test rows:", len(rows))
    print("nonzero reduced rows (last column is the constant):")
    reduced = rref(rows, len(unknown) + 1)
    assert len(rows) == 44442 and reduced == []
    for row in reduced:
        print(*(str(x) for x in row))
