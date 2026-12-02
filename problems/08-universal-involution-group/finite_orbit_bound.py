"""Check the marked stabilizer directions and the Jennings bound."""

from argparse import ArgumentParser
from pathlib import Path


def insert(rows, vector):
    while vector:
        pivot = vector.bit_length() - 1
        if pivot not in rows:
            rows[pivot] = vector
            return True
        vector ^= rows[pivot]
    return False


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("coordinates", type=Path)
    args = parser.parse_args()
    coordinates = {}
    for line in args.coordinates.read_text().splitlines():
        if line.startswith(("BASIS ", "TERM ")):
            _, label, value = line.split()
            coordinates[label] = int(value)
    rows = {}
    for i in range(1, 117):
        assert insert(rows, coordinates[f"B{i}"])
    kernel_basis = ["012303", "0123031", "0123032", "01230312", "01230321"]
    for word in kernel_basis:
        assert insert(rows, coordinates[word]), word

    # Published lower factors of M and layer ranks of the 116 ordinary lifts.
    lower = [4, 6, 8, 18, 24, 44, 60, 60, 32, 12]
    lifts = [0, 0, 0, 0, 0, 0, 24, 48, 32, 12]
    quotient = [a - b for a, b in zip(lower, lifts)]
    last_degree = sum(i * d for i, d in enumerate(quotient, 1))
    triple_factors = [3, 3, 2, 3]
    triple_weight = sum(i * d for i, d in enumerate(triple_factors, 1))
    norm_weight = triple_weight + sum(map(len, kernel_basis))
    orbit_log = sum(quotient) - sum(triple_factors) - len(kernel_basis)
    assert (last_degree, norm_weight, orbit_log) == (844, 63, 136)
    print("Orbit size divides 2^136.")
    print("Augmentation length", last_degree + 1, "and norm weight at least", norm_weight)
    print("Upper-central height at most", last_degree + 1 - norm_weight)


if __name__ == "__main__":
    main()
