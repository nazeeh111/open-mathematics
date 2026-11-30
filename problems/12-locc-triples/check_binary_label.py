"""Numerical designated-label verification; exactness is proved in binary-label.md.

Requires NumPy and SciPy. No numerical result is used as an exact certificate.
"""
from itertools import permutations
from pathlib import Path
import sys

import numpy as np
from scipy.linalg import schur

TOLERANCE = 2e-8


def paired_real_frame(unitary):
    """Fixed real frame of an antiunitary exchanging antipodal eigenspaces."""
    diagonal, eigenvectors = schur(unitary, output="complex")
    eigenvalues = np.diag(diagonal)
    best = min(permutations(range(4)), key=lambda order:
               abs(eigenvalues[order[0]] + eigenvalues[order[1]])
               + abs(eigenvalues[order[2]] + eigenvalues[order[3]]))
    columns = []
    for first, second in (best[:2], best[2:]):
        assert abs(eigenvalues[first] + eigenvalues[second]) < TOLERANCE
        p, q = eigenvectors[:, first], eigenvectors[:, second]
        columns.extend(((p + q) / np.sqrt(2), 1j * (p - q) / np.sqrt(2)))
    frame = np.column_stack(columns)
    assert np.linalg.norm(frame.conj().T @ frame - np.eye(4)) < TOLERANCE
    return frame


def common_hollow_basis(first, second):
    """Simultaneously hollow two traceless ququart unitaries."""
    q_first, q_second = map(paired_real_frame, (first, second))
    transition = q_first.conj().T @ q_second
    symmetric = transition @ transition.T
    candidates = []
    # A generic real combination separates the joint eigenspaces. Trying
    # distinct slopes avoids accidental cancellation in these fixtures;
    # the residual checks, rather than a genericity assumption, decide success.
    for slope in (-3, -2, -1, 0, 1, 2, 3):
        _, rotation = np.linalg.eigh(symmetric.real + slope * symmetric.imag)
        transformed = rotation.T @ symmetric @ rotation
        residual = np.linalg.norm(transformed - np.diag(np.diag(transformed)))
        candidates.append((residual, rotation))
    residual, rotation = min(candidates, key=lambda item: item[0])
    assert residual < TOLERANCE, "No tested combination diagonalized both real forms."
    basis = q_first @ rotation
    assert np.linalg.norm(basis.conj().T @ basis - np.eye(4)) < TOLERANCE
    for unitary in (first, second):
        assert np.max(np.abs(np.diag(basis.conj().T @ unitary @ basis))) < TOLERANCE
    return basis


def check_designated(encodings, designated):
    reference = encodings[designated]
    normalized = [reference.conj().T @ gate for gate in encodings]
    others = [gate for index, gate in enumerate(normalized) if index != designated]
    basis = common_hollow_basis(*others)
    probabilities = []
    for index, gate in enumerate(normalized):
        amplitudes = basis.conj().T @ gate @ basis / 2
        joint = np.abs(amplitudes)**2
        assert abs(joint.sum() - 1) < TOLERANCE
        assert np.max(np.abs(joint.sum(axis=0) - 0.25)) < TOLERANCE
        assert np.max(np.abs(joint.sum(axis=1) - 0.25)) < TOLERANCE
        acceptance = np.trace(joint)
        assert abs(acceptance - int(index == designated)) < TOLERANCE
        if index == designated:
            assert np.linalg.norm(joint - np.eye(4)/4) < TOLERANCE
        probabilities.append(acceptance)
    products = np.column_stack([np.kron(x.conj(), x) for x in basis.T])
    accepting = products @ products.conj().T
    assert np.linalg.norm(accepting @ accepting - accepting) < TOLERANCE
    assert abs(np.trace(accepting) - 4) < TOLERANCE
    # The analytic separable bound is expectation <= trace/4. This
    # projector attains expectation one and trace four on the designated state.
    target = np.eye(4).reshape(-1)/2
    assert abs(np.vdot(target, accepting @ target) - 1) < TOLERANCE
    # Rejection also annihilates every coherent superposition of the two
    # undesignated states under the accepting projector.
    for index, gate in enumerate(normalized):
        if index != designated:
            state = gate.T.reshape(-1)/2
            assert np.linalg.norm(accepting @ state) < TOLERANCE
    return probabilities


def main():
    sys.path.insert(0, str(Path(__file__).with_name("feedback-chart")))
    from instance import encodings
    raw, _ = encodings()
    chart = [np.array([[complex(float(a), float(b)) for a, b in row] for row in gate])
             for gate in raw]
    x = np.array([[0, 1], [1, 0]], complex)
    z = np.diag([1, -1]).astype(complex)
    repeated = [np.eye(4), np.kron(x, np.eye(2)), np.kron(z, np.eye(2))]
    for name, gates in (("strict chart", chart), ("repeated eigenvalues", repeated)):
        for gate in gates:
            assert np.linalg.norm(gate.conj().T @ gate - np.eye(4)) < TOLERANCE
        gram = np.array([[np.trace(a.conj().T @ b)/4 for b in gates] for a in gates])
        assert np.linalg.norm(gram - np.eye(3)) < TOLERANCE
        for direction, directed in (("Alice first", gates), ("Bob first", [g.T for g in gates])):
            for designated in range(3):
                check_designated(directed, designated)
            print(f"{name}, {direction}: all three designated-label tests verified numerically.")
    print(f"Tolerance {TOLERANCE:g}; exact existence and minimum separable trace follow from the proof.")


if __name__ == "__main__":
    main()
