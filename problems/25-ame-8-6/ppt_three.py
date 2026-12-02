"""Full three-copy partial-transpose blocks, in exact polynomial coordinates."""
from collections import Counter
from sys import argv
from fractions import Fraction
from math import comb

from enumerator_three import (
    D, N, GROUP, cycle_count, exact_psd, fixed_moment, inverse, multiply, orbit_map,
    polynomial_power, polynomial_product,
)


def local_polynomials():
    def variable(permutation):
        return 1 << (4 * GROUP.index(permutation))

    identity = variable((0, 1, 2))
    swap12 = variable((1, 0, 2))
    e11 = variable((2, 1, 0))
    e22 = variable((0, 2, 1))
    e12 = variable((1, 2, 0))
    e21 = variable((2, 0, 1))
    plus = {identity: D + 1, swap12: D + 1, e11: -1, e22: -1, e12: -1, e21: -1}
    minus = {identity: D - 1, swap12: 1 - D, e11: -1, e22: -1, e12: 1, e21: 1}
    entries = {(0, 0): {e11: 1}, (0, 1): {e21: 1},
               (1, 0): {e12: 1}, (1, 1): {e22: 1}}
    wedge = {e11 + e22: 1, e12 + e21: -1}
    return plus, minus, entries, wedge


def coefficients():
    """Yield all blocks, including all symmetric-power weights."""
    plus, minus, entries, wedge = local_polynomials()
    orbit = {sum(count << (4*i) for i, count in enumerate(word)): rep
             for word, rep in orbit_map().items()}
    for natural in range(N + 1):
        for anti in range(N - natural + 1):
            sym = N - natural - anti
            for pairs in range(natural // 2 + 1):
                degree = natural - 2 * pairs
                scalar = polynomial_product(polynomial_power(plus, sym), polynomial_power(minus, anti))
                scalar = polynomial_product(scalar, polynomial_power(wedge, pairs))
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
                            for entry, power in zip(((0, 0), (0, 1), (1, 0), (1, 1)),
                                                    (degree-row-col+overlap, col-overlap, row-overlap, overlap)):
                                factor = polynomial_product(factor, polynomial_power(entries[entry], power))
                            for word, val in factor.items():
                                moments[orbit[word]] += mult * val
                        matrix_row.append({k: v for k, v in moments.items() if v})
                    matrix.append(matrix_row)
                yield (natural, anti, pairs), matrix


def evaluate(matrix, moments):
    return [[sum((Fraction(v) * moments[k] for k, v in entry.items()), Fraction())
             for entry in row] for row in matrix]


def main():
    reps = set(orbit_map().values())
    fixed = {r: fixed_moment(r) for r in reps}
    blocks = list(coefficients())
    sizes = Counter(len(matrix) for _, matrix in blocks)
    assert sizes == {1: 25, 2: 20, 3: 16, 4: 12, 5: 9, 6: 6, 7: 4, 8: 2, 9: 1}
    print("PPT block dimensions:", dict(sorted(sizes.items())))
    failures = []
    for label, matrix in blocks:
        known_indices = [i for i in range(len(matrix))
                         if all(fixed[r] is not None for r in matrix[i][i])]
        for i in known_indices:
            indices = [j for j in known_indices if all(fixed[r] is not None for r in matrix[i][j])]
            if not all(fixed[r] is not None for j in indices for k in indices for r in matrix[j][k]):
                indices = [i]
            if not exact_psd(evaluate([[matrix[j][k] for k in indices] for j in indices], fixed)):
                failures.append((label, indices))
    print("Rejections among screened fixed principal subblocks:", failures)
    assert failures == []
    free = sorted(r for r in reps if fixed[r] is None)
    if not free:
        assignments = {"fixed": fixed}
    elif len(argv) > 1:
        if len(argv[1:]) != len(free):
            raise SystemExit(f"Provide one rational value for each free orbit: {free}")
        assignments = {"provided": fixed | dict(zip(free, map(Fraction, argv[1:])))}
    else:
        largest = {
            r: max(Fraction(1, D**sum(c * (3 - cycle_count(multiply(inverse(g), h)))
                                     for c, h in zip(r, GROUP)))
                   for g in GROUP)
            for r in free
        }
        assignments = {"largest": fixed | largest, "zero": fixed | dict.fromkeys(free, Fraction())}
    for name, assignment in assignments.items():
        rejected = [label for label, matrix in blocks if not exact_psd(evaluate(matrix, assignment))]
        print(f"Exact PPT rejections for {name}: {len(rejected)} {rejected}")
        if name in ("largest", "zero"):
            assert rejected == ([(6, 2, 0)] if name == "zero" else [])


if __name__ == "__main__":
    main()
