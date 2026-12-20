"""Numerical realization of the direct ququart discrimination proof.

The solver accepts three 4 by 4 unitary encodings, with Bob indexing rows and
Alice columns. It returns all Kraus matrices after checking completeness and
replaying every terminal history in floating point. The message count describes
this numerical tree only. Exact feasibility and optimality need separate proofs.
"""

import argparse
from itertools import combinations, product
from pathlib import Path

import numpy as np

TOL = 2e-8
PAIRS = tuple(combinations(range(3), 2))
I = np.eye(4, dtype=complex)
Z = np.zeros_like(I)
PAULI = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])


def require(condition, message):
    if not condition:
        raise ValueError(message)


def close(x, y, where):
    error = np.max(np.abs(x - y))
    require(np.isfinite(error) and error < TOL, f"{where} residual {error:.3g}")
    return float(error)


def adj(matrix):
    return matrix.swapaxes(-1, -2).conjugate()


def unit(vector):
    length = np.linalg.norm(vector)
    require(length > TOL, "Unresolved null vector")
    return vector / length


def null(matrix, n=1):
    _, singular, vh = np.linalg.svd(matrix, full_matrices=True)
    require(
        vh.shape[0] - np.count_nonzero(singular > TOL) >= n, "No resolved common kernel"
    )
    result = vh[-n:].conj().T
    close(matrix @ result, 0, "nullspace")
    return result


def skew(x):
    a, b, c = x[::2] + 1j * x[1::2]
    d, e, f = c.conjugate(), -b.conjugate(), a.conjugate()
    return np.array(
        [[0, a, b, c], [-a, 0, d, e], [-b, -d, 0, f], [-c, -e, -f, 0]], complex
    )


J = np.array([skew(x) for x in np.eye(6)])


def rotation(U):
    image = U @ J @ U.T
    result = np.array([[np.vdot(b, e) / 4 for e in image] for b in J])
    close(result.imag, 0, "real exterior action")
    result = result.real
    close(result.T @ result, np.eye(6), "orthogonal exterior action")
    return result


def moving(U):
    equations = (U @ J + J @ U.T).reshape(6, -1).T
    mat = np.vstack((equations.real, equations.imag))
    _, singular, vh = np.linalg.svd(mat, full_matrices=False)
    plane = vh[singular < TOL].T
    require(plane.shape[1] in (2, 4), "Unresolved moving dimension")
    if plane.shape[1] == 2:
        r = rotation(U)
        if plane[:, 1] @ r @ plane[:, 0] < 0:
            plane[:, 1] *= -1
    return plane


def perpendicular(planes):
    """Representatives for W,V,V W*, or None for the signed-axis case."""
    for i, plane in enumerate(planes):
        if plane.shape[1] == 4:
            j, k = (i + 1) % 3, (i + 2) % 3
            v = [None] * 3
            v[j] = planes[j][:, 0]
            v[k] = planes[k] @ null((v[j] @ planes[k])[None, :])[:, 0]
            v[i] = plane @ null(np.stack((v[j], v[k])) @ plane)[:, 0]
            return v
    G, H, K = planes
    Q = H.T @ K
    D = (G.T @ H).T @ np.array([[0.0, 1.0], [-1.0, 0.0]]) @ (G.T @ K)
    q, d = np.linalg.det(Q), np.linalg.det(D)
    b = np.linalg.det(Q + D) - q - d
    disc = b * b - 4 * q * d
    if abs(d) < 1e-12:
        combo = D
    elif disc < 0:
        return None
    else:
        combo = Q + ((-b + np.sqrt(disc)) / (2 * d)) * D
    x = null(combo.T)[:, 0]
    y = null(np.stack((x @ Q, x @ D)))[:, 0]
    h, k = H @ x, K @ y
    g = G @ null(np.stack((h, k)) @ G)[:, 0]
    return g, h, k


def hollow_basis(U, lines):
    """Simultaneous real diagonalization in the fixed space of L_12."""
    g, h, k = lines
    close(np.array(lines) @ np.array(lines).T, np.eye(3), "orthogonal representatives")
    X = skew(g) @ U[1].conj()
    Y = adj(U[1]) @ skew(k) @ U[2].conj()
    Z0 = adj(U[2]) @ skew(h)
    cols = np.column_stack((I + Y, 1j * (I - Y)))
    vectors = np.linalg.svd(np.vstack((cols.real, cols.imag)), full_matrices=False)[0][
        :, :4
    ]
    fixed = vectors[:4] + 1j * vectors[4:]
    close(Y @ fixed.conj(), fixed, "fixed conjugation")
    close(adj(fixed) @ fixed, I, "orthonormal fixed basis")
    pieces = [fixed]
    for matrix in (X @ Y.conj(), Z0 @ Y.conj()):
        for part in ("real", "imag"):
            refined = []
            for piece in pieces:
                block = getattr(adj(piece) @ matrix @ piece, part)
                vals, vectors = np.linalg.eigh(block)
                cut = 1 + np.flatnonzero(np.diff(vals) > 1e-9)
                refined.extend(piece @ v for v in np.split(vectors, cut, axis=1))
            pieces = refined
    basis = np.column_stack(pieces)
    for i, j in PAIRS:
        close(np.diag(adj(basis) @ adj(U[i]) @ U[j] @ basis), 0, "hollow basis")
    return basis


def signed_plane(r, sign):
    _, basis = np.linalg.eigh(r + r.T)
    cols = basis[:, :2] if sign < 0 else basis[:, -2:]
    close(r @ cols, sign * cols, "signed eigenspace")
    return cols


def select_axis(U, planes):
    T, S = rotation(U[1]), rotation(U[2])
    R = S @ T.T
    _, H, K = planes
    cosine = np.trace(T) / 2
    quarter = T - T.T
    for t in (1, -1):
        D = t / 2 * np.eye(6) + quarter / (4 * (1 - t * cosine))
        F = H.T @ D @ K
        if t * np.linalg.det(F) >= 0:
            continue
        E = signed_plane(T, t)
        vals, lines = np.linalg.eig(E.T @ S.T @ E)
        close(vals.imag, 0, "real compression eigenvalues")
        for val, line in zip(vals, lines.T):
            r = val.real
            w = unit(E @ line.real)
            tangent = S.T @ w - r * w
            if np.linalg.norm(tangent) > 1e-8:
                z = unit(tangent)
            else:
                r = 1 if r > 0 else -1
                z = null(
                    np.vstack((E.T, signed_plane(S, r).T, signed_plane(R, t * r).T @ T))
                )[:, 0]
            area = np.outer(z, w) - np.outer(w, z)
            score = np.linalg.norm(z + t * T @ z + S @ area @ S.T @ w)
            if score < 1:
                P = (I + 1j * skew(z) @ adj(skew(w))) / 2
                close(P @ P, P, "first projection")
                eigen, basis = np.linalg.eigh(P)
                close(eigen, np.array([0, 0, 1, 1]), "rank two")
                return [basis[:, 2:], basis[:, :2]], w, score
    raise ValueError("No numerically resolved successful signed eigenline")


def filters(X, w):
    directions = 1j * J @ adj(skew(w))
    eqs = np.array(
        [[np.trace(adj(X[i]) @ g @ X[j]) for g in directions] for i, j in PAIRS]
    )
    v = null(np.vstack((w, eqs.real, eqs.imag)))[:, 0]
    H = 1j * skew(v) @ adj(skew(w))
    close(adj(H), H, "Hermitian filter direction")
    close(H @ H, I, "filter involution")

    def trace_polynomial(t):
        F = I + t * H
        a, b, c = X
        return np.trace(adj(a) @ F @ b @ adj(b) @ F @ c @ adj(c) @ F @ a).real

    center = trace_polynomial(0)
    if abs(center) < 1e-13:
        return [I, Z]
    require(center < 0, "Center of trace polynomial is not strictly negative")

    def root(x):
        endpoint = trace_polynomial(x)
        require(endpoint >= -TOL, "Endpoint of trace polynomial has wrong sign")
        if abs(endpoint) < 1e-13:
            return x
        y = 0
        for _ in range(60):
            mid = (x + y) / 2
            if trace_polynomial(mid) < 0:
                y = mid
            else:
                x = mid
        return (x + y) / 2

    s, t = root(-1), root(1)

    def kraus(r, a):
        return (np.sqrt(a * (1 + r)) * (I + H) + np.sqrt(a * (1 - r)) * (I - H)) / 2

    return [kraus(s, t / (t - s)), kraus(t, -s / (t - s))]


def qubit(X):
    traces = []
    for i, j in PAIRS:
        cross = adj(X[i]) @ X[j]
        close(cross.trace(), 0, "conditional trace")
        coeff = np.trace(PAULI @ cross, axis1=1, axis2=2)
        traces.extend((coeff.real, coeff.imag))
    axis = null(np.array(traces))[:, 0]
    return np.linalg.eigh(np.einsum("i,ijk->jk", axis, PAULI))[1]


def terminal(X):
    provisional = []
    for row in X[1:]:
        norm = np.vdot(row, row).real
        provisional.append(row @ adj(row) / norm if norm > 1e-20 else Z)
    p, q = provisional
    return np.array([I - p - q, p, q])


def blank_tree():
    A = np.zeros((4, 4, 4), complex)
    B = np.zeros((4, 2, 4, 4), complex)
    C = np.zeros((4, 2, 2, 4, 4), complex)
    D = np.zeros((4, 2, 2, 3, 4, 4), complex)
    B[:, 0] = I
    C[:, :, 0] = I
    D[:, :, :, 0] = I
    return A, B, C, D


def replay(gates, tree, *, with_errors=False):
    """Check local completeness and terminal amplitudes in floating point.

    A[a] and C[a,b,c] act on Alice. B[a,b] and D[a,b,c,j] act on Bob.
    A, B and C carry the three message indices. The local readout is j.
    Return probabilities, optionally paired with maximum absolute errors.
    """
    A, B, C, D = tree
    for k, shape in zip(tree, ((4,), (4, 2), (4, 2, 2), (4, 2, 2, 3)), strict=True):
        require(k.shape == (*shape, 4, 4), "Wrong tree shape")
    errors = {"completeness": 0.0, "amplitude": 0.0}
    for name, values in zip(("first", "filter", "reply", "terminal"), tree):
        err = close((adj(values) @ values).sum(axis=-3), I, name + " completeness")
        errors["completeness"] = max(errors["completeness"], err)
    probs = np.zeros((3, 3))
    for a, b, c in product(range(4), range(2), range(2)):
        X = (B[a, b] @ gates @ (C[a, b, c] @ A[a]).T) / 2
        for j in range(3):
            out = D[a, b, c, j] @ X
            err = close(out[np.arange(3) != j], 0, "wrong-label amplitude")
            errors["amplitude"] = max(errors["amplitude"], err)
            probs[:, j] += (np.abs(out) ** 2).sum(axis=(1, 2))
    errors["probability"] = close(probs, np.eye(3), "readout probabilities")
    return (probs, errors) if with_errors else probs


def protocol(gates):
    """Construct the tree for a (3,4,4) array of complex unitary encodings.

    Return (A,B,C,D), a numerical report and the computed probability matrix.
    A one-message approximation can pass even when exact one-way LOCC fails.
    Call with gates.transpose(0,2,1) to exchange the initiating party.
    """
    gates = np.asarray(gates, dtype=complex)
    require(gates.shape == (3, 4, 4), "Expected three 4 by 4 encoding matrices")
    require(np.isfinite(gates).all(), "Non-finite input")
    close(adj(gates) @ gates, I, "unitary input")
    close(
        gates.reshape(3, -1).conj() @ gates.reshape(3, -1).T,
        4 * np.eye(3),
        "orthogonality",
    )
    U = adj(gates[0]) @ gates
    U *= np.exp(-0.25j * np.angle(np.linalg.det(U)))[:, None, None]
    planes = [moving(x) for x in (U[1], U[2], U[2] @ adj(U[1]))]
    lines = perpendicular(planes)
    tree = blank_tree()
    A, B, C, D = tree
    if lines is not None:
        label = "one message"
        for a, r in enumerate(hollow_basis(U, lines).T):
            A[a] = np.outer(r.conj(), r)
    else:
        frames, w, score = select_axis(U, planes)
        label = f"three messages, support norm {score:.12g}"
        for a, M in enumerate(frames):
            A[a, :2] = M.T
            X = U @ M
            for b, K in enumerate(filters(X, w)):
                B[a, b] = K @ adj(gates[0])
                for c, r in enumerate(qubit(K @ X).T):
                    C[a, b, c, :2, :2] = np.outer(r.conj(), r)
    for a, b, c in product(range(4), range(2), range(2)):
        D[a, b, c] = terminal(B[a, b] @ gates @ (C[a, b, c] @ A[a]).T)
    probs, errors = replay(gates, tree, with_errors=True)
    report = (
        f"Numerical tree only ({label}).\n"
        f"Floating-point replay uses absolute tolerance {TOL:g}.\n"
        f"Maximum completeness residual {errors['completeness']:.6g}\n"
        f"Maximum wrong-label amplitude {errors['amplitude']:.6g}\n"
        f"Maximum probability residual {errors['probability']:.6g}\n"
        "Exact discrimination and a minimum message count require separate proofs."
    )
    return tree, report, probs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="NumPy .npy file of shape (3,4,4)")
    parser.add_argument("--output", type=Path, help="new .npz file for A,B,C,D")
    args = parser.parse_args()
    gates = np.load(args.input, allow_pickle=False)
    tree, report, probs = protocol(gates)
    print(report)
    print(probs)
    if args.output:
        with args.output.open("xb") as f:
            np.savez(f, **dict(zip(("A", "B", "C", "D"), tree)))


if __name__ == "__main__":
    main()
