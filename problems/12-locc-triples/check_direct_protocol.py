"""Exercise both alternatives and challenge input and readout validation."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

import numpy as np
from balanced_inputs import encodings
from replay_node_protocol import PARAMETERS, complex_matrix

from direct_protocol import TOL, protocol, replay


def sample(parameters):
    return np.array([complex_matrix(gate) for gate in encodings(parameters)])


def fixtures():
    # The example of Section 5, with the two global phases removed.
    eta = (3 + 4j) / 5
    w = np.diag([1, -1, 1j, -1j])
    v = np.diag([1, -1, -eta.conjugate(), eta.conjugate()]) @ np.eye(4)[[1, 0, 3, 2]]
    endpoint = np.array([np.eye(4), w, v])
    repeated = np.array([np.eye(4), np.diag([1, -1, 1, -1]), np.diag([1, 1, -1, -1])])
    return (
        endpoint,
        repeated,
        sample((*PARAMETERS[:6], -1, *PARAMETERS[7:])),
        sample(PARAMETERS),
    )


def numerical_case(tree, report):
    """Count messages from the tree and check the scope of its description."""
    _, B, C, _ = tree
    case = "one" if not np.any(B[:, 1]) and not np.any(C[:, :, 1]) else "three"
    if not report.startswith(f"Numerical tree only ({case} message"):
        raise RuntimeError("Missing or inconsistent numerical tree label")
    return case


def check_near_repeated():
    # Nathanson, Eq. (3). Both phases and their ratio are nonreal, ruling
    # out an exact one-way protocol even for the very small first angle.
    omega, gamma = np.exp(1e-9j), (5 + 12j) / 13
    x = np.array([[0, 1], [1, 0]])
    z = np.diag([1, -1])
    gates = np.stack(
        [np.eye(4), np.kron(np.diag([omega, 1]), x), np.kron(np.diag([gamma, 1]), z)]
    )
    tree, report, probs = protocol(gates)
    case = numerical_case(tree, report)
    # Sum over the transcripts independently using Alice-first tensor order.
    A, B, C, D = tree
    states = gates.transpose(0, 2, 1).reshape(3, 16).T / 2
    actual = np.zeros_like(probs)
    worst = 0.0
    for a, b, c, j in product(range(4), range(2), range(2), range(3)):
        op = np.kron(C[a, b, c] @ A[a], D[a, b, c, j] @ B[a, b])
        out = op @ states
        worst = max(worst, np.abs(out[:, np.arange(3) != j]).max())
        actual[:, j] += (np.abs(out) ** 2).sum(axis=0)
    np.testing.assert_allclose(actual, probs, atol=1e-14, rtol=0)
    _, errors = replay(gates, tree, with_errors=True)
    np.testing.assert_allclose(worst, errors["amplitude"], atol=1e-15, rtol=0)
    if case == "one" and not 0 < worst < TOL:
        raise RuntimeError("An inexact one-message tree must have a nonzero residual")
    if f"Maximum wrong-label amplitude {errors['amplitude']:.6g}" not in report:
        raise RuntimeError("Numerical report omitted the wrong-label residual")
    print(f"Near repeated spectrum, {case}-message numerical tree.")
    print(f"Maximum wrong-label amplitude {worst:.6g}")


def check_bell_triples():
    """Translate the first Weyl label to the identity and drop pair order."""
    x = np.roll(np.eye(4, dtype=complex), 1, axis=0)
    z = np.diag([1, 1j, -1, -1j])
    weyl = [
        np.linalg.matrix_power(x, i) @ np.linalg.matrix_power(z, j)
        for i, j in product(range(4), repeat=2)
    ]
    count = 0
    worst = 0.0
    for i, j in combinations(range(1, 16), 2):
        gates = np.stack([weyl[0], weyl[i], weyl[j]])
        tree, report, probabilities = protocol(gates)
        if numerical_case(tree, report) != "one":
            raise RuntimeError(f"Missed one-message tree for Weyl pair {(i, j)}")
        count += 1
        worst = max(worst, np.max(abs(probabilities - np.eye(3))))
    print(f"Numerically checked {count} one-message Weyl trees. Worst residual {worst:.3g}")


def check():
    rng = np.random.default_rng(121250)
    inputs = fixtures()

    def unitary():
        matrix = rng.standard_normal((4, 4)) + 1j * rng.standard_normal((4, 4))
        return np.linalg.qr(matrix)[0]

    counts = Counter()
    worst = 0.0
    for i in range(64):
        if i < 32:
            gates = inputs[i % 4]
        else:
            params = [*rng.integers(4, 32, size=6), *rng.integers(-30, 31, size=3)]
            gates = sample(tuple(Fraction(int(t), 7) for t in params))
        gates = unitary() @ gates[rng.permutation(3)] @ unitary()
        gates *= np.exp(2j * np.pi * rng.random(3))[:, None, None]
        if i % 3 == 0:
            gates = gates.transpose(0, 2, 1)
        tree, report, probabilities = protocol(gates)
        counts[numerical_case(tree, report)] += 1
        worst = max(worst, np.max(abs(probabilities - np.eye(3))))
    if not counts["one"] or not counts["three"]:
        raise RuntimeError("A protocol alternative was missed")
    print(
        f"Numerically checked {counts['one']} one-message and {counts['three']} three-message trees."
    )
    print(f"Maximum probability residual {worst:.3g}")
    def reject(action, expected):
        try:
            action()
        except ValueError as failure:
            if expected not in str(failure):
                raise
            return
        raise RuntimeError(f"Missed failure in {expected}")

    data = inputs[-1]
    reject(lambda: protocol(data[[0, 0, 2]]), "orthogonality")
    reject(lambda: protocol(data * 0.5), "unitary input")
    reject(lambda: protocol(data[:2]), "Expected three")
    bad = data.copy()
    bad[1, 3, 0] = np.nan
    reject(lambda: protocol(bad), "Non-finite")
    tree, _, _ = protocol(data)
    broken = tuple(k.copy() for k in tree)
    broken[0][0] *= 0.5
    reject(lambda: replay(data, broken), "first completeness")
    # Swapping answer labels preserves every completeness equation.
    # The final branch check must still catch the resulting errors.
    swapped = (*tree[:3], tree[3][:, :, :, [1, 0, 2]])
    reject(lambda: replay(data, swapped), "wrong-label amplitude")
    print("Rejected four invalid inputs, an incomplete instrument and swapped readouts.")


if __name__ == "__main__":
    check()
    check_bell_triples()
    check_near_repeated()
