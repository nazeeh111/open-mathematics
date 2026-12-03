"""Search for sparse rational contraction slices of the sixteen-term core."""
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path

from flips import load, rank_mod


SLOTS = (4, 9, 12, 15, 17, 19, 22, 25, 28, 32, 34, 35, 38, 40, 44, 48)


def exact_rank(matrix):
    rows = [list(map(Fraction, row)) for row in matrix]
    basis = {}
    for row in rows:
        for i, basis_row in basis.items():
            if row[i]:
                row = [a - row[i] * b for a, b in zip(row, basis_row)]
        i = next((j for j, value in enumerate(row) if value), None)
        if i is not None:
            basis[i] = [entry / row[i] for entry in row]
    return len(basis)


def choose_coordinates(vectors):
    rows = list(zip(*vectors))
    # Greedily prefer original coordinates which have few nonzero entries.
    selected = []
    for index in sorted(range(len(rows)), key=lambda i: sum(bool(x) for x in rows[i])):
        if rank_mod([rows[j] for j in selected] + [rows[index]]) > len(selected):
            selected.append(index)
    assert len(selected) == exact_rank(rows) == 8
    return selected


def main():
    fixture = Path(__file__).with_name("baseline48.json")
    baseline = load(fixture)
    terms = [baseline[i - 1] for i in SLOTS]
    projected = []
    for axis in range(3):
        vectors = [term[0][axis] for term in terms]
        indices = choose_coordinates(vectors)
        projected.append([tuple(v[i] for i in indices) for v in vectors])
        print("Mode", axis+1, "coordinates", [i + 1 for i in indices], flush=True)

    for axis in range(3):
        a, b, c = (projected[(axis + i) % 3] for i in range(3))
        scales = [scale for _, scale in terms]
        size = 8
        scaled = [int(scale * 64) for scale in scales]
        assert all(scale * 64 == entry for scale, entry in zip(scales, scaled))
        matrices = [[tuple(scale * x * y for y in w) for x in v]
                    for v, w, scale in zip(b, c, scaled)]
        histogram = Counter()
        mod_three_histogram = Counter()
        low_rank = {i: [] for i in range(1, 5)}
        for dual in product((0, 1, -1), repeat=size):
            if next((value for value in dual if value), 0) != 1:
                continue
            coeffs = [sum(x * y for x, y in zip(dual, term)) for term in a]
            nonzero = [(d, i) for i, d in enumerate(coeffs) if d]
            contraction = [[sum(d * matrices[i][p][q] for d, i in nonzero)
                            for q in range(size)] for p in range(size)]
            mod_three_histogram[rank_mod(contraction, 3)] += 1
            rank = rank_mod(contraction)
            if rank < size:
                rank = exact_rank(contraction)
            histogram[rank] += 1
            for i, vectors in low_rank.items():
                if rank <= i and len(vectors) < size and rank_mod(vectors + [dual]) > len(vectors):
                    vectors.append(dual)
        print("Mode", axis+1, "slice ranks", sorted(histogram.items()), flush=True)
        print("Mode", axis+1, "slice ranks over F3", sorted(mod_three_histogram.items()), flush=True)
        print("Spans at rank cutoffs", {i: len(v) for i, v in low_rank.items()}, flush=True)
        for rank in (1, 2):
            print("Rank <=", rank, "independent duals", low_rank[rank], flush=True)


if __name__ == "__main__":
    main()
