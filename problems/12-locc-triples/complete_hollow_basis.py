"""Complete one hollow vector for I, W, V to a hollow orthonormal basis.

Run with Python and NumPy. The checks use floating-point arithmetic. The
mathematical existence statement is established by the accompanying proof.
"""

import numpy as np


DEFAULT_TOLERANCE = 1e-9

# Compressions of left multiplication by i, j, k on the quaternion basis
# (1, i, j, k), with the scalar coordinate removed.
J1 = np.array([[0, 0, 0], [0, 0, -1], [0, 1, 0]])
J2 = np.array([[0, 0, 1], [0, 0, 0], [-1, 0, 0]])
J3 = np.array([[0, -1, 0], [1, 0, 0], [0, 0, 0]])


def _check_close(actual, expected, tolerance, message):
    if not np.allclose(actual, expected, atol=tolerance, rtol=0):
        raise ValueError(message)


def _left_multiplication(axis, compression):
    matrix = np.zeros((4, 4))
    matrix[1:, 1:] = compression
    matrix[axis + 1, 0] = 1
    matrix[0, axis + 1] = -1
    return matrix


L1 = _left_multiplication(0, J1)
L2 = _left_multiplication(1, J2)


def _symmetrize_row(matrix, pivot, tolerance):
    """Return D, S with matrix = D @ S and S symmetric."""
    others = [index for index in range(3) if index != pivot]
    index = max(others, key=lambda other: abs(matrix[pivot, other]))
    diagonal = np.ones(3, dtype=complex)
    if abs(matrix[pivot, index]) > tolerance:
        diagonal[pivot] = matrix[pivot, index] / matrix[index, pivot]
        diagonal[pivot] /= abs(diagonal[pivot])
    symmetric = diagonal.conj()[:, None] * matrix
    _check_close(symmetric, symmetric.T, tolerance, "Row rephasing failed.")
    return diagonal, symmetric


def _groups(values, tolerance):
    """Group indices with eigenvalues close to the first value in their group."""
    groups = []
    for index, value in enumerate(values):
        for group in groups:
            if abs(value - values[group[0]]) <= tolerance:
                group.append(index)
                break
        else:
            groups.append([index])
    return groups


def _coordinate_basis(block, tolerance):
    """Choose a real basis of a degenerate space from projected coordinate vectors."""
    projector = block @ block.T
    vectors = []
    for vector in projector.T:
        candidate = vector.copy()
        for chosen in vectors:
            candidate -= (chosen @ candidate) * chosen
        norm = np.linalg.norm(candidate)
        if norm > tolerance:
            vectors.append(candidate / norm)
        if len(vectors) == block.shape[1]:
            return np.column_stack(vectors)
    raise ValueError("Could not construct the degenerate eigenspace basis.")


def _diagonalize_symmetric_unitary(matrix, tolerance):
    """Return a real orthogonal basis and complex diagonal entries."""
    real_values, basis = np.linalg.eigh(matrix.real)
    for group in _groups(real_values, tolerance):
        block = basis[:, group]
        imaginary = block.T @ matrix.imag @ block
        scalar = np.trace(imaginary) / len(group)
        if np.max(np.abs(imaginary - scalar * np.eye(len(group)))) > tolerance:
            _, rotation = np.linalg.eigh(imaginary)
            basis[:, group] = block @ rotation
        elif len(group) > 1:
            basis[:, group] = _coordinate_basis(block, tolerance)
    diagonalized = basis.T @ matrix @ basis
    diagonal = np.diag(diagonalized)
    _check_close(
        diagonalized, np.diag(diagonal), tolerance,
        "The symmetric unitary did not diagonalize in a real basis.",
    )
    return basis, diagonal


def _real_hollow_rotation(matrix, tolerance):
    """Find a real orthogonal rotation with zero diagonal for a traceless form."""
    if np.max(np.abs(np.diag(matrix))) <= tolerance:
        return np.eye(len(matrix))
    values, basis = np.linalg.eigh(matrix)
    low, high = values[0], values[-1]
    if not low < 0 < high:
        raise ValueError("The real form should have eigenvalues of both signs.")
    first = np.sqrt(high / (high - low))
    last = np.sqrt(-low / (high - low))
    hollow_vector = first * basis[:, 0] + last * basis[:, -1]
    other_vector = -last * basis[:, 0] + first * basis[:, -1]
    complement = np.column_stack((basis[:, 1:-1], other_vector))
    rotation = _real_hollow_rotation(complement.T @ matrix @ complement, tolerance)
    return np.column_stack((hollow_vector, complement @ rotation))


def _complete(w, v, vector, tolerance):
    w = np.asarray(w, dtype=complex)
    v = np.asarray(v, dtype=complex)
    x = np.asarray(vector, dtype=complex)
    if w.shape != (4, 4) or v.shape != (4, 4) or x.shape != (4,):
        raise ValueError("Expected two 4×4 gates and a length-four vector.")
    if not np.isfinite(tolerance) or tolerance <= 0:
        raise ValueError("The tolerance must be finite and positive.")
    norm = np.linalg.norm(x)
    if not np.isfinite(norm) or norm == 0:
        raise ValueError("The hollow vector must have finite nonzero norm.")
    x = x / norm
    relatives = (w, v, w.conj().T @ v)
    for gate in relatives:
        _check_close(gate.conj().T @ gate, np.eye(4), tolerance, "A gate is not unitary.")
        _check_close(np.trace(gate), 0, tolerance, "A relative trace is nonzero.")

    columns = np.column_stack((x, w @ x, v @ x))
    _check_close(columns.conj().T @ columns, np.eye(3), tolerance, "The ray is not hollow.")
    _, _, right = np.linalg.svd(columns.conj().T)
    coordinates = np.column_stack((columns, right[-1, :].conj()))
    a = (L1.T @ coordinates.conj().T @ w @ coordinates)[1:, 1:]
    b = (L2.T @ coordinates.conj().T @ v @ coordinates)[1:, 1:]
    d1, s = _symmetrize_row(a, 0, tolerance)
    d2, t = _symmetrize_row(b, 1, tolerance)

    orthogonal, phases = _diagonalize_symmetric_unitary(s, tolerance)
    takagi = orthogonal * np.exp(-0.5j * np.angle(phases))
    rotation, phases = _diagonalize_symmetric_unitary(takagi.T @ t @ takagi, tolerance)
    takagi = takagi @ rotation

    hermitian = d1.conj()[:, None] * J3 * d2[None, :]
    # If the two off-diagonal entries are a,b, dividing by sqrt(a*b)
    # makes the two entries conjugate because both have unit modulus.
    hermitian /= np.sqrt(hermitian[0, 1] * hermitian[1, 0])
    _check_close(hermitian, hermitian.conj().T, tolerance, "Relative phase is not Hermitian.")
    rotated_blocks = 0
    for group in _groups(phases, tolerance):
        block = takagi[:, group]
        restricted = (block.T @ hermitian @ block.conj()).real
        if np.max(np.abs(np.diag(restricted))) > tolerance:
            takagi[:, group] = block @ _real_hollow_rotation(restricted, tolerance)
            rotated_blocks += 1

    basis = np.column_stack((x, coordinates[:, 1:] @ takagi))
    _check_close(basis.conj().T @ basis, np.eye(4), tolerance, "Output is not orthonormal.")
    for gate in relatives:
        _check_close(np.diag(basis.conj().T @ gate @ basis), 0, tolerance, "Output is not hollow.")
    for vector in basis.T:
        outputs = np.column_stack((vector, w @ vector, v @ vector))
        _check_close(outputs.conj().T @ outputs, np.eye(3), tolerance,
                     "The three conditional Bob vectors are not orthonormal.")
    return basis, d1, d2, rotated_blocks


def complete_hollow_basis(w, v, vector, *, tolerance=DEFAULT_TOLERANCE):
    """Return a complex 4×4 matrix whose columns form the completed basis.

    The first column is the supplied vector normalized. W and V are the two
    other encodings in the convention with the first encoding equal to I.
    The tolerance is absolute. Ill-conditioned or malformed inputs may
    raise ValueError if the numerical result fails validation.
    """
    basis, _, _, _ = _complete(w, v, vector, tolerance)
    return basis


def _fixture(relative_phases):
    """Encode a known Takagi basis with two nontrivial row phases."""
    orthogonal = np.array([[1, -1, 0], [1, 1, 0], [0, 0, np.sqrt(2)]]) / np.sqrt(2)
    takagi = orthogonal * np.exp(1j * np.array([0.0, 0.4, -0.3]))
    s = takagi.conj() @ takagi.conj().T
    t = (takagi.conj() * relative_phases) @ takagi.conj().T
    w = np.eye(4, dtype=complex)
    v = np.eye(4, dtype=complex)
    w[1:, 1:] = np.array([1j, 1, 1])[:, None] * s
    v[1:, 1:] = np.array([1, -1j, 1])[:, None] * t
    return L1 @ w, L2 @ v


def main():
    # With these phases the repeated two-dimensional block has a nonzero
    # real diagonal, so the final real rotation is needed.
    w, v = _fixture(np.array([1, 1, 1j]))
    x = np.eye(4)[0]
    basis, d1, d2, blocks = _complete(w, v, x, DEFAULT_TOLERANCE)
    assert abs(d1[0] - 1) > 0.1 and abs(d2[1] - 1) > 0.1
    assert blocks == 1
    assert np.array_equal(basis[:, 0], x)
    print("Repeated-phase fixture verified (two row rephasings, one block rotation).")

    # Conjugate the same exact construction by the Fourier basis so the
    # supplied hollow ray is no longer a computational basis vector.
    fourier = np.exp(0.5j * np.pi * np.outer(np.arange(4), np.arange(4))) / 2
    basis = complete_hollow_basis(
        fourier @ w @ fourier.conj().T,
        fourier @ v @ fourier.conj().T,
        fourier @ x,
    )
    _check_close(basis[:, 0], fourier @ x, DEFAULT_TOLERANCE, "Ray was not retained.")
    print("Fourier-conjugated fixture verified (supplied hollow ray retained).")


if __name__ == "__main__":
    main()
