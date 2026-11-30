"""Search for a detector violation while varying the relative eigenbasis. Requires NumPy."""
import numpy as np

from search_detectors import dual_maximizer, gaussian_matrix, rank_truncation


def polar_unitary(matrix):
    left, _, right = np.linalg.svd(matrix, full_matrices=False)
    return left @ right


def encodings(frame, sheet):
    probabilities = abs(frame)**2
    contrasts = (probabilities[::2, ::2] - probabilities[::2, 1::2]
                 - probabilities[1::2, ::2] + probabilities[1::2, 1::2])
    a, b, c, d = contrasts.flatten()
    denominator = 2 * (a*b - c*d)
    if abs(denominator) < 1e-12:
        return None
    q = (c*c + d*d - a*a - b*b) / denominator
    if abs(q) >= 1:
        return None
    t = q + 1j * sheet * np.sqrt(1 - q*q)
    w_bar = -(a + b*t) / (c + d*t)
    if abs(abs(w_bar) - 1) > 1e-9:
        return None
    w = w_bar.conjugate()
    matrices = np.stack((np.eye(4), np.diag([1, -1, w, -w]),
                         (frame * np.array([1, -1, t, -t])) @ frame.conj().T))
    assert np.allclose(np.einsum("iab,jab->ij", matrices.conj(), matrices), 4*np.eye(3))
    return matrices


def optimize(matrices, witness, rank, steps):
    size = witness.shape[0] // 4
    previous = 0.0
    for iteration in range(steps):
        witness = witness / np.linalg.norm(witness)
        tensor = witness.reshape(4, size, 4, size)
        blocks = np.einsum("kij,iajb->kab", matrices.conj(), tensor) / 2
        detectors, scores = zip(*(dual_maximizer(block, rank) for block in blocks))
        score = sum(scores)
        if iteration + 1 == steps or abs(score - previous) < 1e-12:
            break
        previous = score
        combined = np.einsum("kij,kab->iajb", matrices, np.stack(detectors))
        witness = rank_truncation(combined.reshape(witness.shape), rank)
    return score, witness


def run(rng, rank, size, trials):
    best = 0.0
    for trial in range(trials):
        sheet = rng.choice([1, -1])
        while True:
            frame = polar_unitary(gaussian_matrix(rng, (4, 4)))
            matrices = encodings(frame, sheet)
            if matrices is not None:
                break
        witness = rank_truncation(gaussian_matrix(rng, (4*size, 4*size)), rank)
        score, witness = optimize(matrices, witness, rank, 75)
        for step in range(90):
            noise = gaussian_matrix(rng, (4, 4))
            new_frame = polar_unitary(frame + (0.25 * 0.03**(step/90)) * noise)
            candidate = encodings(new_frame, sheet)
            if candidate is None:
                continue
            value, vector = optimize(candidate, witness, rank, 12)
            if value > score:
                frame, matrices, score, witness = new_frame, candidate, value, vector
        score, witness = optimize(matrices, witness, rank, 120)
        best = max(score, best)
        if score > 1 + 1e-7:
            # A discovery needs an independent exact reconstruction.
            np.savez("detector_candidate.npz", encodings=matrices, witness=witness, score=score)
            return trial + 1, best
    return trials, best


if __name__ == "__main__":
    rng = np.random.default_rng(20261130)
    for rank, size, trials in ((2, 3, 45), (2, 4, 20), (3, 4, 25)):
        count, score = run(rng, rank, size, trials)
        print(f"r={rank} n={size} starts={count} largest observed score={score:.10f}", flush=True)
        if score > 1 + 1e-7:
            break
