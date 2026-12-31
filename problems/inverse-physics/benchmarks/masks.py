"""Compare two unknown-geometry tanks with unit current using two solvers.

The FFT solver uses the disk with pulled-back Robin coefficients. The P1
solver assembles triangles and actual Robin line integrals on the deformed
physical boundary. The proof in proofs/mask.py is a separate computation.
"""

import json
from pathlib import Path

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import splu

from inverse_physics.fem import mesh

A = 0.98
BETA = 1.01
D = 0.49
ETA = 0.2
RADIUS = 1.0504
COEF = np.array([1, 0.6, 0.13, 0.012, 0.0004])
TAU = 2 * np.pi


def profile(theta, frequency):
    beta = BETA + (ETA * np.cos(frequency * theta) if frequency else np.zeros_like(theta))
    z = A * (beta / D - 1)
    return beta * z, z


def shape(z, n):
    if n == 0:
        return RADIUS * z
    return sum(c * z ** (1 + i * n) / (1 + i * n) for i, c in enumerate(COEF))


def area(n):
    if n == 0:
        return np.pi * RADIUS**2
    return float(np.pi * sum(c * c / (1 + i * n) for i, c in enumerate(COEF)))


def mask(kind, theta, n):
    if kind == "all":
        return np.ones_like(theta)
    if kind == "quarter":
        return (theta < 0.5 * np.pi).astype(float)
    if kind == "texture":
        return (np.cos(n * theta) > 0).astype(float)
    raise ValueError("unrecognized mask")


def fourier(n, step, kind="all", *, frequency=None, size=8192):
    """Midpoint Fourier discretization with a constant Robin preconditioner."""
    if n < 0 or size % 2 or size < 8 * max(n, frequency or 0):
        raise ValueError("undersampled boundary")
    theta = (np.arange(size) + 0.5) * (TAU / size)
    metal = (theta < np.pi).astype(float)
    speed, z = profile(theta, n)
    g = speed / (z + step * mask(kind, theta, n if frequency is None else frequency))
    avg = (np.max(g) + np.min(g)) / 2
    scale = 1 / (np.arange(size // 2 + 1) + avg)
    u = np.full(size, 0.5)
    for _ in range(110):
        update = np.fft.irfft(np.fft.rfft(g * metal + (avg - g) * u) * scale, n=size)
        if np.max(abs(update - u)) < 2.0e-14:
            u = update
            break
        u = update
    else:
        raise ValueError("Robin solve did not converge")
    j = g * (metal - u)
    if abs(np.mean(j)) > 2.0e-12:
        raise ValueError("unbalanced current")
    return float(1 / (TAU * np.mean(j * metal)))


def physical(n, step, kind, rings, *, frequency=None):
    """Ground one metal terminal and apply one total ampere."""
    arcs = 8 * rings
    z, cells = mesh(2, rings, 871, 0.0, arcs)
    point = shape(z, n)
    y = point[cells]
    area = ((y[:, 1] - y[:, 0]).conj() * (y[:, 2] - y[:, 0])).imag / 2
    if np.min(area) <= 0:
        raise ValueError("invalid mapped mesh")
    edge = np.roll(y, 1, axis=1) - np.roll(y, -1, axis=1)
    local = (edge[:, :, None] * edge[:, None, :].conj()).real / (4 * area[:, None, None])
    i = np.arange(2 * arcs)
    j = (i + 1) % len(i)
    terminal = len(point) + (i >= arcs).astype(int)
    centers = (i + 0.5) * TAU / len(i)
    _, z0 = profile(centers, n)
    impedance = z0 + step * mask(kind, centers, n if frequency is None else frequency)
    added = abs(point[j] - point[i]) / (6 * impedance)
    wall = np.array([[2.0, 1.0, -3.0], [1.0, 2.0, -3.0], [-3.0, -3.0, 6.0]])
    values = np.concatenate((local, added[:, None, None] * wall))
    pos = np.vstack((cells, np.stack((i, j, terminal), axis=-1)))
    row = np.broadcast_to(pos[:, :, None], values.shape).ravel()
    col = np.broadcast_to(pos[:, None, :], values.shape).ravel()
    count = len(point) + 2
    mat = coo_matrix((values.ravel(), (row, col)), shape=(count, count)).tocsc()
    b = np.zeros(count)
    b[-2:] = [1.0, -1.0]
    u = np.r_[splu(mat[:-1, :-1]).solve(b[:-1]), 0.0]
    if np.max(abs(mat @ u - b)) > 1.0e-9:
        raise ValueError("physical solver defect")
    return float(u[-2]), float(np.sum(area))


def run():
    sequence = []
    ref = [fourier(0, i * A, size=65536) for i in range(3)]
    for n in (4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768):
        size = max(16384, 16 * n)
        powers = [fourier(n, i * A, size=size) for i in range(3)]
        # This is a numerical agreement test, not the continuum certificate.
        coarse = [fourier(n, i * A, size=size // 2) for i in range(3)]
        gap = abs(np.array(powers) - ref)
        record = dict(
            n=n,
            size=size,
            area=area(n),
            powers=powers,
            gaps=gap.tolist(),
            halved_grid_change=float(max(abs(np.array(coarse) - powers))),
        )
        if n >= 16384:
            assert gap[0] < 20 / n and gap[1] < 20 / n and gap[2] > 0.010
        sequence.append(record)
        print(n, area(n), gap, record["halved_grid_change"], flush=True)
    independent = []
    for n in (0, 8):
        for kind, mult in [("all", 0), ("quarter", 1), ("texture", 1), ("all", 2)]:
            p = fourier(n, A * mult, kind, frequency=8, size=65536)
            for rings in (32, 64):
                u, mesh_area = physical(n, A * mult, kind, rings, frequency=8)
                independent.append(
                    dict(
                        n=n,
                        multiplier=mult,
                        mask=kind,
                        rings=rings,
                        spectral=p,
                        physical=u,
                        disagreement=abs(u - p),
                        mesh_area=mesh_area,
                    )
                )
                print(n, kind, mult, rings, abs(p - u), flush=True)
    return dict(
        angle_labels=True,
        step=A,
        reference_radius=RADIUS,
        reference_area=area(0),
        reference_powers=ref,
        sequence=sequence,
        independent=independent,
    )


if __name__ == "__main__":
    record = run()
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(record, indent=2, allow_nan=False) + "\n"
    )
