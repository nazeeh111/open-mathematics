"""Numerically construct and replay the three-message protocol for m21 = -3/2.

Run with Python 3 and NumPy. All probability checks use the original input
coefficient matrices U_i/2. This is a floating-point replay of one fixture.
"""
from fractions import Fraction
from itertools import combinations

import numpy as np

from balanced_inputs import encodings
from check_directional import discriminator, hodge_basis, rotation


PARAMETERS = (2, 3, 4, 1, 2, 3, Fraction(-3, 2), 2, -3)
PAIRS = tuple(combinations(range(3), 2))
PAULI = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
TOL = 2e-9


def check(actual, target):
    np.testing.assert_allclose(actual, target, rtol=0, atol=TOL)


def complex_matrix(rows):
    return np.array([[complex(re, im) for re, im in row] for row in rows])


def skew_matrix(bivector):
    result = np.zeros((4, 4), dtype=complex)
    for (i, j), value in zip(combinations(range(4), 2), bivector):
        result[i, j], result[j, i] = value, -value
    return result


def first_measurement(gates):
    rotations = np.array([rotation(gate) for gate in gates], dtype=float)
    t, s = rotations[0].T @ rotations[1:]
    _, basis = np.linalg.eigh(t + t.T)
    for sign, plane in ((-1, basis[:, :2]), (1, basis[:, -2:])):
        vals, vecs = np.linalg.eig(plane.T @ s.T @ plane)
        for val, col in zip(vals, vecs.T):
            if abs(val.imag) > TOL:
                continue
            w = plane @ col.real
            y = s.T @ w
            tangent = y - w * (w @ y)
            tangent /= np.linalg.norm(tangent)
            j = np.outer(tangent, w) - np.outer(w, tangent)
            score = np.linalg.norm(j @ w + t @ j @ t.T @ w + s @ j @ y)
            if score >= 1 - TOL:
                continue
            # The Plücker bivector encodes the range P. Alice measures its conjugate.
            hodge = complex_matrix(hodge_basis()) / np.sqrt(2)
            omega = skew_matrix(hodge @ (w + 1j * tangent) / np.sqrt(2))
            projector = omega @ omega.conj().T
            vals_p, frame = np.linalg.eigh(projector)
            check(vals_p, [0, 0, 1, 1])
            axis = np.sqrt(2) * skew_matrix(hodge @ w)
            check(axis @ axis.conj(), -np.eye(4))
            print(f"Node sign {sign:+d}, support score {score:.10f}")
            return [frame[:, 2:], frame[:, :2]], axis
    raise ValueError("No strictly successful regular node found on the fixture")


def hermitian_basis():
    eye = np.eye(4, dtype=complex)
    basis = [np.outer(v, v) for v in eye]
    for i, j in combinations(range(4), 2):
        mat = np.outer(eye[i], eye[j])
        basis.extend([mat + mat.T, 1j * (mat - mat.T)])
    return np.array(basis)


def filter_direction(branch, axis):
    def equations(h):
        commutator = h @ axis - axis @ h.conj()
        overlaps = [np.trace(branch[i].conj().T @ h @ branch[j]) for i, j in PAIRS]
        values = np.r_[h.trace(), commutator.ravel(), overlaps]
        return np.r_[values.real, values.imag]

    basis = hermitian_basis()
    mat = np.array([equations(h) for h in basis]).T
    _, singular, vh = np.linalg.svd(mat, full_matrices=False)
    kernel = vh[singular < 1e-10]
    if not len(kernel):
        raise ValueError("No quaternionic filter direction")
    # Pick an independent column of the orthogonal nullspace projector.
    projector = kernel.T @ kernel
    coeff = projector[:, np.argmax(projector.diagonal())]
    h = np.einsum("i,ijk->jk", coeff, basis)
    h /= np.linalg.eigvalsh(h)[-1]
    check(equations(h), 0)
    check(np.linalg.eigvalsh(h), [-1, -1, 1, 1])
    return h


def bob_filters(branch, axis):
    h = filter_direction(branch, axis)
    eye = np.eye(4)

    def cubic(t):
        effect = eye + t * h
        g = [np.trace(a.conj().T @ effect @ a).real / 2 for a in branch]
        value = np.prod(g)
        for i, j in PAIRS:
            overlap = branch[i].conj().T @ effect @ branch[j]
            value -= g[3-i-j] * np.linalg.norm(overlap)**2 / 2
        return value

    if cubic(0) <= 0:
        raise ValueError("Fixture should be strictly subcritical")
    def root(endpoint):
        inside, outside = 0.0, float(endpoint)
        if cubic(outside) > TOL:
            raise ValueError("Cubic did not bracket a root")
        for _ in range(58):
            mid = (inside + outside) / 2
            if cubic(mid) > 0:
                inside = mid
            else:
                outside = mid
        return (inside + outside) / 2

    low, high = root(-1), root(1)
    effects = [high/(high-low) * (eye + low*h), -low/(high-low) * (eye + high*h)]
    check(sum(effects), eye)
    filters = []
    for effect in effects:
        vals, vecs = np.linalg.eigh(effect)
        if min(vals) < -TOL:
            raise ValueError("Negative Bob effect")
        filters.append((vecs * np.sqrt(np.maximum(vals, 0))) @ vecs.conj().T)
    return filters


def qubit_basis(filtered):
    rows = []
    for i, j in PAIRS:
        gram = filtered[i].conj().T @ filtered[j]
        check(gram.trace(), 0)
        coeff = np.trace(PAULI @ gram, axis1=1, axis2=2)
        rows.extend([coeff.real, coeff.imag])
    _, _, vh = np.linalg.svd(rows, full_matrices=False)
    axis = vh[-1]
    check(rows @ axis, 0)
    _, basis = np.linalg.eigh(np.einsum("i,ijk->jk", axis, PAULI))
    return basis


def replay():
    exact = encodings(PARAMETERS)
    if discriminator(exact) >= 0:
        raise ValueError("Expected the negative-discriminant fixture")
    gates = np.array([complex_matrix(gate) for gate in exact])
    frames, axis = first_measurement(exact)
    check(sum(frame.conj() @ frame.T for frame in frames), np.eye(4))
    probabilities = np.zeros((3, 3))
    leaves = 0
    for frame in frames:
        # Bob rows, Alice columns. Her first Kraus matrix is frame.T.
        first = gates @ frame / 2
        check(np.linalg.norm(first, axis=(1, 2))**2, 0.5)
        branch = 2 * gates[0].conj().T @ first
        check([np.trace(branch[i].conj().T @ branch[j]) for i, j in PAIRS], 0)
        filters = bob_filters(branch, axis)
        kraus = [f @ gates[0].conj().T for f in filters]
        check(sum(k.conj().T @ k for k in kraus), np.eye(4))
        for k in kraus:
            filtered = k @ first
            basis = qubit_basis(filtered)
            check(basis.conj() @ basis.T, np.eye(2))
            for col in basis.T:
                vectors = (filtered @ col).T
                weights = np.linalg.norm(vectors, axis=0)**2
                if min(weights) < 1e-10:
                    raise ValueError("Unexpected zero-probability fixture branch")
                check(vectors.conj().T @ vectors, np.diag(weights))
                out, _ = np.linalg.qr(vectors, mode="complete")
                projectors = [np.outer(u, u.conj()) for u in out.T]
                projectors[0] += projectors.pop()
                check(sum(projectors), np.eye(4))
                for label, p in enumerate(projectors):
                    check(p @ p, p)
                    probabilities[:, label] += np.linalg.norm(p @ vectors, axis=0)**2
                leaves += 1
    check(probabilities, np.eye(3))
    print(f"{leaves} communication transcripts; input-by-declared-label probabilities")
    print(np.array2string(probabilities, precision=12))
    print(f"Maximum absolute probability error {np.max(abs(probabilities - np.eye(3))):.3g}")


if __name__ == "__main__":
    replay()
