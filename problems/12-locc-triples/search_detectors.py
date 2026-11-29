"""Alternating lower bounds for a pure-ensemble discrimination obstruction."""
import numpy as np


def gaussian_matrix(rng, shape):
    return rng.normal(size=shape) + 1j * rng.normal(size=shape)


def rank_truncation(matrix, rank):
    left, values, right = np.linalg.svd(matrix, full_matrices=False)
    return (left[:, :rank] * values[:rank]) @ right[:rank]


def dual_maximizer(matrix, rank):
    """Return an unnormalized maximizing detector and squared dual norm."""
    left, values, right = np.linalg.svd(matrix, full_matrices=False)
    for count in range(rank):
        level = values[count:].sum() / (rank - count)
        if level >= values[count] - 1e-14:
            break
    detector_values = np.maximum(values, level)
    score = values @ detector_values
    return (left * detector_values) @ right, score


def lower_bound(encodings, size, rank, rng, steps=80):
    dimension = encodings.shape[1]
    shape = (dimension * size, dimension * size)
    witness = rank_truncation(gaussian_matrix(rng, shape), rank)
    previous = 0.0
    for _ in range(steps):
        witness /= np.linalg.norm(witness)
        tensor = witness.reshape(dimension, size, dimension, size)
        blocks = np.einsum("kij,iajb->kab", encodings.conj(), tensor) / np.sqrt(dimension)
        detectors, scores = zip(*(dual_maximizer(block, rank) for block in blocks))
        score = sum(scores)
        assert score >= previous - 1e-9
        if score - previous < 1e-10:
            break
        previous = score
        combined = np.einsum("kij,kab->iajb", encodings, np.stack(detectors))
        witness = rank_truncation(combined.reshape(shape), rank)
    return score


def triples(rng):
    identity = np.eye(2)
    x = np.array([[0, 1], [1, 0]])
    y = np.array([[0, -1j], [1j, 0]])
    z = np.diag([1, -1])
    yield "bell_control", np.stack((identity, x, z))
    phases = np.array([0.61, -0.61, 0.61 + np.pi, -0.61 + np.pi])
    clock = np.diag(np.exp(1j * phases))
    generators = [np.kron(x, identity), np.kron(y, identity), np.kron(z, x), np.kron(z, y)]
    for family in ("anticommuting", "quaternion"):
        for index in range(5):
            if family == "anticommuting":
                weights = rng.normal(size=4)
                unitary = sum(w * g for w, g in zip(weights / np.linalg.norm(weights), generators))
            else:
                axis = rng.normal(size=3)
                a, b, c = axis / np.linalg.norm(axis)
                unitary = np.array([[0, -a, -b, -c], [a, 0, -c, b],
                                    [b, c, 0, -a], [c, -b, a, 0]])
            row_phases = np.diag(np.exp(1j * rng.uniform(-np.pi, np.pi, 4)))
            yield f"{family}_{index}", np.stack((np.eye(4), clock, row_phases @ unitary))


def main():
    ensemble_rng = np.random.default_rng(20261129)
    search_rng = np.random.default_rng(12)
    print("triple,auxiliary_dimension,partial_sum,best_score")
    for label, encodings in triples(ensemble_rng):
        dimension = encodings.shape[1]
        assert np.allclose(np.einsum("lab,kab->lk", encodings.conj(), encodings),
                           dimension * np.eye(3))
        assert all(np.allclose(u @ u.conj().T, np.eye(dimension)) for u in encodings)
        for rank in (1, 2, 3, 4):
            size = dimension * rank
            # A smaller detector embeds by zero padding and exposes different local maxima.
            sizes = sorted({size, max(rank + 1, 3)})
            score = max(lower_bound(encodings, trial_size, rank, search_rng)
                        for trial_size in sizes for _ in range(4))
            if rank >= dimension - 1:
                # A singular pencil of the first two unitaries, tensored
                # with a rank-one auxiliary, supplies the exact lower bound 1.
                score = max(score, 1.0)
            if label == "bell_control" and rank == 1:
                assert np.isclose(score, 1.5)
            print(f"{label},{size},{rank},{score:.10f}", flush=True)


if __name__ == "__main__":
    main()
