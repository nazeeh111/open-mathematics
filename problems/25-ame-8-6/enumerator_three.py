"""Reduce the 3-copy AME feasibility relaxation to moment orbits."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import permutations
from math import comb

from enumerator import D, N

GROUP = tuple(permutations(range(3)))
IDENTITY = GROUP[0]


def multiply(left, right):
    return tuple(left[right[i]] for i in range(3))


def inverse(permutation):
    return tuple(permutation.index(i) for i in range(3))


def cycle_count(permutation):
    fixed = sum(i == permutation[i] for i in range(3))
    return {0: 1, 1: 2, 3: 3}[fixed]


def inventories(total, slots=6):
    if slots == 1:
        yield (total,)
        return
    for first in range(total + 1):
        yield from ((first,) + tail for tail in inventories(total - first, slots - 1))


def actions():
    """Left and right common permutations and inversion."""
    for left in GROUP:
        for right in GROUP:
            for invert in (False, True):
                image = tuple(
                    multiply(left, multiply(inverse(g) if invert else g, right))
                    for g in GROUP
                )
                yield tuple(image.index(g) for g in GROUP)


def orbit_map():
    transforms = tuple(actions())
    return {
        inventory: min(tuple(inventory[i] for i in transform) for transform in transforms)
        for inventory in inventories(N)
    }


@cache
def fixed_moment(representative):
    """Exact trace from site support or a single copy-pair contraction."""
    proposed = set()
    for center, multiplicity in zip(GROUP, representative):
        if multiplicity < N - N // 2:
            continue
        exponent = sum(
            count * (3 - cycle_count(multiply(inverse(center), g)))
            for g, count in zip(GROUP, representative)
        )
        proposed.add(Fraction(1, D**exponent))
    for source in range(3):
        for target in range(3):
            linked = sum(count for g, count in zip(GROUP, representative)
                         if g[source] == target)
            if linked < N - N // 2:
                continue
            remaining_sources = tuple(i for i in range(3) if i != source)
            remaining_targets = tuple(i for i in range(3) if i != target)
            first = remaining_sources[0]
            switches = sum(
                count for g, count in zip(GROUP, representative)
                if (g[source] if g[first] == target else g[first]) != remaining_targets[0]
            )
            proposed.add(Fraction(1, D ** (N - linked + min(switches, N - switches))))
    assert len(proposed) <= 1, (representative, proposed)
    return next(iter(proposed), None)


def blocks():
    """Compressed Fourier blocks, labelled by sign sites and Schur powers."""
    for standard_sites in range(N + 1):
        for sign_sites in range(N - standard_sites + 1):
            for wedge_pairs in range(standard_sites // 2 + 1):
                degree = standard_sites - 2 * wedge_pairs
                weights = [w for w in range(degree + 1) if (2 * w - degree) % 3 == 0]
                paired = sum(2 * w < degree for w in weights)
                midpoint = degree % 2 == 0 and (sign_sites + wedge_pairs) % 2 == 0
                dimension = paired + midpoint
                if dimension:
                    yield (standard_sites, sign_sites, wedge_pairs), dimension



def polynomial_product(left, right):
    # Each count occupies four bits. Total degree at most eight prevents carry.
    result = Counter()
    for a, x in left.items():
        for b, y in right.items():
            result[a + b] += x * y
    return {power: coefficient for power, coefficient in result.items() if coefficient}


def polynomial_power(polynomial, exponent):
    result = {0: 1}
    for _ in range(exponent):
        result = polynomial_product(result, polynomial)
    return result


def coefficients():
    """Exact congruence matrices in the real symmetric-power weight bases."""
    trivial = tuple(1 for _ in GROUP)
    sign = tuple(-1 if cycle_count(g) == 2 else 1 for g in GROUP)
    basis = ((1, -1, 0), (0, 1, -1))
    entries = {
        (i, j): tuple(sum(basis[i][g[k]] * basis[j][k] for k in range(3)) for g in GROUP)
        for i in range(2)
        for j in range(2)
    }

    def linear(values):
        return {1 << (4*j): value
                for j, value in enumerate(values) if value}

    entries = {ij: linear(values) for ij, values in entries.items()}
    wedge = Counter(polynomial_product(entries[0, 0], entries[1, 1]))
    wedge.subtract(polynomial_product(entries[0, 1], entries[1, 0]))
    wedge = {k: 2*v for k, v in wedge.items() if v}
    orbit = {sum(count << (4*i) for i, count in enumerate(word)): rep
             for word, rep in orbit_map().items()}
    for (standard, minus, pairs), dimension in blocks():
        degree = standard - 2 * pairs
        scalar = polynomial_power(linear(trivial), N - standard - minus)
        scalar = polynomial_product(scalar, polynomial_power(linear(sign), minus))
        scalar = polynomial_product(scalar, polynomial_power(wedge, pairs))
        entry_powers = {ij: [polynomial_power(value, n) for n in range(degree + 1)]
                        for ij, value in entries.items()}
        matrix = []
        for row in range(degree + 1):
            matrix_row = []
            for col in range(degree + 1):
                if col < row:
                    matrix_row.append(matrix[col][row])
                    continue
                moments = Counter()
                for overlap in range(max(0, row + col - degree), min(row, col) + 1):
                    mult = comb(degree, row) * comb(row, overlap) * comb(degree - row, col - overlap)
                    factor = scalar
                    for ij, power in zip(((0, 0), (0, 1), (1, 0), (1, 1)),
                                         (degree-row-col+overlap, col-overlap, row-overlap, overlap)):
                        factor = polynomial_product(factor, entry_powers[ij][power])
                    for word, coefficient in factor.items():
                        moments[orbit[word]] += mult * coefficient
                matrix_row.append({k: v for k, v in moments.items() if v})
            matrix.append(matrix_row)
        yield (standard, minus, pairs), dimension, matrix


def exact_psd(matrix):
    """Symmetric Schur complements with a zero-pivot kernel test."""
    matrix = [row[:] for row in matrix]
    for k in range(len(matrix)):
        pivot = matrix[k][k]
        if pivot < 0:
            return False
        if pivot == 0:
            if any(matrix[k][j] for j in range(k + 1, len(matrix))):
                return False
            continue
        for i in range(k + 1, len(matrix)):
            for j in range(k + 1, len(matrix)):
                matrix[i][j] -= matrix[i][k] * matrix[k][j] / pivot
    return True


def candidate_checks():
    """Screen exact rational assignments using a shared coefficient traversal."""
    from math import lcm

    reps = sorted(set(orbit_map().values()))
    identity_value = 1 + 3 * Fraction(1, D**N) + 2 * Fraction(1, D**(2*N))
    assignments = {label: {} for label in ("zero", "Haar", "largest term")}
    for rep in reps:
        fixed = fixed_moment(rep)
        contributions = [
            Fraction(1, D**sum(count * (3 - cycle_count(multiply(inverse(center), g)))
                               for g, count in zip(GROUP, rep)))
            for center in GROUP
        ]
        guesses = (Fraction(0), sum(contributions) / identity_value, max(contributions))
        for assignment, guess in zip(assignments.values(), guesses):
            assignment[rep] = fixed if fixed is not None else guess
    for assignment in assignments.values():
        scale = lcm(*(q.denominator for q in assignment.values()))
        for rep in reps:
            assignment[rep] = int(scale * assignment[rep])
    failures = {label: [] for label in assignments}
    for label, rank, coefficients_matrix in coefficients():
        for name, assignment in assignments.items():
            matrix = [[Fraction(sum(v * assignment[k] for k, v in entry.items()))
                       for entry in row] for row in coefficients_matrix]
            if not exact_psd(matrix):
                failures[name].append(label)
    return failures


def main():
    orbits = orbit_map()
    by_size = defaultdict(Counter)
    for representative in set(orbits.values()):
        status = "free" if fixed_moment(representative) is None else "fixed"
        by_size[max(representative)][status] += 1
    print(f"{len(orbits)} inventories in {len(set(orbits.values()))} orbits")
    for largest_count, counts in sorted(by_size.items()):
        print(f"largest multiplicity {largest_count}: {counts['fixed']} fixed, {counts['free']} free")

    print("nonzero compressed PSD block dimensions:", dict(sorted(Counter(dim for _, dim in blocks()).items())))
    rejections = candidate_checks()
    assert rejections == {"zero": [(0, 8, 0)], "Haar": [], "largest term": []}
    for candidate, failures in rejections.items():
        print(f"blocks rejecting {candidate}: {failures}")


if __name__ == "__main__":
    main()
