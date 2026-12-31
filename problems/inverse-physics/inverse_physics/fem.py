"""Independent piecewise affine FEM with finite metal arcs and Robin contacts.

The polygonal domain, triangulation, material sampling and current enforcement
are independent of the Fourier/panel solver. No synthetic data are loaded.
"""

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import splu
from scipy.spatial import Delaunay


def mesh(count, rings, seed, phase, arcs, fitted=()):
    """Scattered interior points and exact angular electrode endpoints."""
    if rings < 4 or count < 2 or arcs % 4 or arcs < 4:
        raise ValueError("rings>=4 and positive multiple of four subdivisions required")
    rng = np.random.default_rng(seed)
    k = np.arange(1, 1 + int(np.pi * (rings - 1) ** 2))
    theta = np.pi * (3 - np.sqrt(5)) * k + rng.uniform(-0.17, 0.17, len(k)) / np.sqrt(k)
    core = np.sqrt(k / np.pi) / rings * np.exp(1j * theta)
    for disk in fitted:
        core = core[abs(core - disk.center) > disk.radius + 0.52 / rings]
        n = max(16, int(np.ceil(2 * np.pi * disk.radius * rings * 1.3)))
        core = np.r_[core, disk.center + disk.radius * np.exp(2j * np.pi * np.arange(n) / n)]
        m = np.arange(1, 1 + int(np.pi * max(0, disk.radius * rings - 0.65) ** 2))
        core = np.r_[core, disk.center + np.sqrt(m / np.pi) / rings * np.exp(2.4j * m)]
    n = count * arcs
    circle = np.exp(1j * (phase + 2 * np.pi * np.arange(n) / n))
    points = np.r_[circle, core]
    faces = Delaunay(np.column_stack([points.real, points.imag])).simplices
    return points, faces


class FiniteTank:
    def __init__(
        self, count=16, rings=30, arcs=12, contact=0.04, seed=91, phase=0.0, fitted=(), direction=1
    ):
        self.count = count
        self.contact = np.broadcast_to(np.asarray(contact, float), (count,)).copy()
        if (
            not np.all(self.contact > 0)
            or not np.isfinite(self.contact).all()
            or direction not in (-1, 1)
        ):
            raise ValueError("invalid contact or numbering")
        x, tri = mesh(count, rings, seed, phase, arcs, fitted)
        self.points, self.tri = x, tri
        self.center = x[tri].mean(axis=1)
        y = x[tri]
        area = np.abs(((y[:, 1] - y[:, 0]).conj() * (y[:, 2] - y[:, 0])).imag) / 2
        if np.min(area) <= 1e-16:
            raise ValueError("degenerate mesh")
        self.area = area
        edge = np.roll(y, 1, axis=1) - np.roll(y, -1, axis=1)
        self.local = (edge[:, :, None] * edge[:, None, :].conj()).real / (4 * area[:, None, None])
        self.n = len(x) + count
        pos, matrix = [], []
        for e in range(count):
            for offset in range(-arcs // 4, arcs // 4):
                i = (direction * e * arcs + offset) % (count * arcs)
                j = (i + 1) % (count * arcs)
                pos.append([i, j, len(x) + e])
                matrix.append(
                    abs(x[i] - x[j])
                    / (6 * self.contact[e])
                    * np.array([[2, 1, -3], [1, 2, -3], [-3, -3, 6]])
                )
        self.contact_matrix = self._assemble(np.array(pos), np.array(matrix))

    def _assemble(self, pos, entries):
        rows = np.broadcast_to(pos[:, :, None], entries.shape).ravel()
        cols = np.broadcast_to(pos[:, None, :], entries.shape).ravel()
        return coo_matrix((entries.ravel(), (rows, cols)), shape=(self.n, self.n)).tocsc()

    def response(self, disks=(), conductivity=None, return_fields=False):
        sig = np.ones(len(self.tri))
        if conductivity is not None:
            sig *= conductivity(self.center)
        for disk in disks:
            sig[abs(self.center - disk.center) < disk.radius] += disk.contrast
        if np.min(sig) <= 0 or not np.isfinite(sig).all():
            raise ValueError("conductivity must be finite and positive")
        mat = self._assemble(self.tri, self.local * sig[:, None, None]) + self.contact_matrix
        b = np.zeros((self.n, self.count))
        b[-self.count :] = np.eye(self.count) - 1 / self.count
        # Ground the final metal electrode, solve, then move to mean-free gauge.
        field = np.zeros_like(b)
        field[:-1] = splu(mat[:-1, :-1]).solve(b[:-1])
        defect = np.linalg.norm(mat @ field - b) / np.linalg.norm(b)
        if defect > 1e-8 or not np.isfinite(defect):
            raise ArithmeticError(f"linear residual {defect} exceeded tolerance")
        field -= field[-self.count :].mean(axis=0)
        r = field[-self.count :].copy()
        if return_fields:
            return r, field[: -self.count], defect
        return r
