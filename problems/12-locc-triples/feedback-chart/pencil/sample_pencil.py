"""Optional NumPy search for subcritical exterior-square pencil points."""

from argparse import ArgumentParser

import numpy as np

from check_endpoint import CHART, SO, WEDGE, hodge_basis, lift_map
from instance import encodings as fixture_enclosures

# check_endpoint put the neighboring chart on the path. The chart sampler
# itself is one level further up.
import sys

sys.path.insert(0, str(CHART.parent))
from search_spectral_chart import encodings, polar_unitary


def complex_array(matrix):
    return np.array([[complex(float(a), float(b)) for a, b in row] for row in matrix])


HODGE = complex_array(hodge_basis()) / np.sqrt(2)
spin_matrices, inverse_differential = lift_map(hodge_basis())
SPIN = np.array(list(map(complex_array, spin_matrices)))
LIFT = np.array(inverse_differential, dtype=float)


def rotation(gate):
    matrix = np.array(
        [
            [gate[a, c] * gate[b, d] - gate[a, d] * gate[b, c] for c, d in WEDGE]
            for a, b in WEDGE
        ]
    )
    phase = np.exp(-0.5j * np.angle(np.linalg.det(gate)))
    transformed = phase * HODGE.conj().T @ matrix @ HODGE
    if np.max(abs(transformed.imag)) > 1e-8:
        raise ArithmeticError("Exterior-square matrix is not approximately real.")
    return transformed.real


def analyze(gates, steps):
    rotations = np.array(list(map(rotation, gates)))
    minimum = np.inf
    candidates = 0
    verified = 0
    for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        for angle in np.linspace(0, np.pi, steps, endpoint=False):
            base = np.cos(angle) * rotations[i] + np.sin(angle) * rotations[j]
            for root in np.linalg.eigvals(rotations[k].T @ base):
                if abs(root.imag) > 1e-8:
                    continue
                left, singular_values, _ = np.linalg.svd(
                    base - root.real * rotations[k]
                )
                if singular_values[-2] < 1e-6:
                    continue
                w = left[:, -1]
                pulled = rotations.transpose(0, 2, 1) @ w
                _, values, directions = np.linalg.svd(pulled)
                if values[1] < 1e-7:
                    continue
                if any(
                    abs(pulled[a] @ pulled[b]) > 1 - 1e-10
                    for a, b in ((0, 1), (0, 2), (1, 2))
                ):
                    continue
                candidates += 1
                a, b = directions[:2]
                bivector = np.outer(b, a) - np.outer(a, b)
                coefficients = LIFT @ np.array([bivector[r, s] for r, s in SO])
                generator = 2 * np.einsum("i,ijk->jk", coefficients, SPIN)
                projector = (np.eye(4) + generator) / 2
                residual = max(
                    abs(np.trace(projector @ gates[r].conj().T @ gates[s]))
                    for r, s in ((0, 1), (0, 2), (1, 2))
                )
                if residual > 1e-7:
                    continue
                verified += 1
                normals = np.einsum("iab,bc,ic->ia", rotations, bivector, pulled)
                minimum = min(minimum, np.linalg.norm(normals.sum(axis=0)))
    return candidates, verified, minimum


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--count", type=int, default=25, help="Accepted random chart inputs."
    )
    parser.add_argument(
        "--steps", type=int, default=120, help="Angular samples per permutation."
    )
    parser.add_argument("--seed", type=int, default=71089)
    options = parser.parse_args()
    if options.count < 0 or options.steps < 1:
        parser.error("Require a nonnegative count and a positive number of steps.")
    rng = np.random.default_rng(options.seed)
    fixture = np.array(list(map(complex_array, fixture_enclosures()[0])))
    print(
        "exact fixture at floating point (candidates, orthogonal, minimum):",
        analyze(fixture, options.steps),
    )
    successful = 0
    for index in range(options.count):
        gates = None
        while gates is None:
            sample = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
            gates = encodings(polar_unitary(sample), 1)
        result = analyze(gates, options.steps)
        successful += result[-1] < 1
        print(index, result)
    print(f"Sampled {successful}/{options.count} random inputs with a score below one.")


if __name__ == "__main__":
    main()
