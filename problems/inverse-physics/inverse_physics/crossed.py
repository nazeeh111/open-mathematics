"""Two switched electrode pairs, a tensor background and a continuum comparison.

The disk is approximated by a polygon. Only the active two metals are present
in each solve. The other arcs are insulated. Each contact can have an
independent positive impedance on every edge. This optional solver uses SciPy.
"""

import numpy as np
from scipy.linalg import eigvalsh
from scipy.sparse import block_diag, coo_matrix
from scipy.sparse.linalg import splu


def _stiffness(indices, blocks, n):
    rows = np.broadcast_to(indices[:, :, None], blocks.shape)
    cols = np.broadcast_to(indices[:, None, :], blocks.shape)
    return coo_matrix((blocks.ravel(), (rows.ravel(), cols.ravel())), shape=(n, n)).tocsc()


def _solve(matrix, loads):
    values = np.zeros_like(loads)
    free = matrix[1:, 1:].tocsc()
    values[1:] = splu(free).solve(loads[1:])
    residual = np.linalg.norm(matrix @ values - loads) / np.linalg.norm(loads)
    if not np.isfinite(residual) or residual > 2e-8:
        raise ArithmeticError(f"large grounded residual {residual}")
    return values, float(residual)


class SwitchedTank:
    """Log-radial P1 triangles resolving a small central change.

    The function passed to pair() and compare() receives complex triangle
    centroids and returns either one real scalar or a symmetric 2x2 matrix
    per element. A positive scalar for the whole medium is accepted too.
    """

    def __init__(self, sectors=96, layers=10, octaves=10):
        if any(type(i) is not int for i in (sectors, layers, octaves)) or (
            sectors < 32 or sectors % 16 or layers < 2 or octaves < 1
        ):
            raise ValueError("use a multiple of 16 sectors >=32, at least 2 layers per octave")
        self.sectors = sectors
        theta = np.arange(sectors) * (2 * np.pi / sectors)
        radii = 2.0 ** (-np.arange(layers * octaves + 1) / layers)
        z = (radii[:, None] * np.exp(1j * theta)).ravel()
        self.z = np.r_[z, 0j]
        n = len(self.z)
        rings = np.arange(n - 1).reshape(len(radii), sectors)
        a, b = rings[:-1].ravel(), np.roll(rings[:-1], -1, axis=1).ravel()
        e, f = a + sectors, b + sectors
        # Choose diagonals symmetrically about both electrode axes.
        keep = a % 2 == 0
        inner = rings[-1]
        self.tri = np.vstack(
            [
                np.column_stack([a[keep], b[keep], f[keep]]),
                np.column_stack([a[keep], f[keep], e[keep]]),
                np.column_stack([a[~keep], b[~keep], e[~keep]]),
                np.column_stack([b[~keep], f[~keep], e[~keep]]),
                np.column_stack([inner, np.roll(inner, -1), np.full(sectors, n - 1)]),
            ]
        )
        y = self.z[self.tri]
        self.center = y.mean(axis=1)
        twice = ((y[:, 1] - y[:, 0]).conj() * (y[:, 2] - y[:, 0])).imag
        if np.any(twice <= 0):
            raise ValueError("degenerate triangulation")
        self.area = twice / 2
        edge = np.roll(y, -1, axis=1) - np.roll(y, 1, axis=1)
        self.gradient = np.stack([edge.imag, -edge.real], axis=-1) / twice[:, None, None]
        self.edge_angles = theta + np.pi / sectors
        self.edge_length = 2 * np.sin(np.pi / sectors)

    def tensors(self, field):
        a = np.asarray(field(self.center) if callable(field) else field)
        if np.iscomplexobj(a) or not np.isfinite(a).all():
            raise ValueError("finite real conductivities required")
        if a.ndim <= 1:
            a = np.broadcast_to(a, (len(self.center),))[:, None, None] * np.eye(2)
        elif a.shape == (2, 2):
            a = np.broadcast_to(a, (len(self.center), 2, 2))
        if a.shape != (len(self.center), 2, 2) or not np.allclose(
            a, a.transpose(0, 2, 1), atol=1e-12, rtol=0
        ):
            raise ValueError("one symmetric matrix per element required")
        if np.any(np.linalg.eigvalsh(a)[:, 0] <= 0):
            raise ValueError("strict ellipticity required")
        return a.astype(float, copy=False)

    def bulk(self, field):
        a = self.tensors(field)
        vals = (self.gradient @ a @ self.gradient.transpose(0, 2, 1)) * self.area[:, None, None]
        return _stiffness(self.tri, vals, len(self.z))

    def pair(self, field, axis, contact=0.08, *, packed=False):
        if axis not in (0, 1):
            raise ValueError("choose axis 0 or 1")
        z = np.broadcast_to(
            np.asarray(contact(self.edge_angles) if callable(contact) else contact, float),
            (self.sectors,),
        )
        if not np.isfinite(z).all() or np.any(z <= 0):
            raise ValueError("finite positive edge impedances required")
        n = len(self.z)
        bulk = self.bulk(field)
        mat = block_diag([bulk, np.zeros((2, 2))], format="csc")
        edges = np.arange(-self.sectors // 16, self.sectors // 16)
        edge_terms = np.array([[2.0, 1.0, -3.0], [1.0, 2.0, -3.0], [-3.0, -3.0, 6.0]])
        for m in (0, 1):
            pts = (edges + (axis + 2 * m) * self.sectors // 4) % self.sectors
            where = np.column_stack([pts, (pts + 1) % self.sectors, np.full(len(pts), n + m)])
            vals = (self.edge_length / (6 * z[pts]))[:, None, None] * edge_terms
            mat = mat + _stiffness(where, vals, n + 2)
        rhs = np.zeros(n + 2)
        rhs[-2:] = [1.0, -1.0]
        sol, defect = _solve(mat, rhs)
        power = float(sol[-2] - sol[-1])
        if not packed:
            return power
        grad = np.einsum("ti,tij->tj", sol[self.tri], self.gradient)
        return power, grad, defect

    def neumann(self, field, density):
        """Edgewise samples integrated using the trapezoidal load and balanced."""
        raw = np.asarray(density(self.edge_angles) if callable(density) else density)
        if (
            raw.ndim not in (1, 2)
            or raw.shape[0] != self.sectors
            or not np.isfinite(raw).all()
            or np.iscomplexobj(raw)
        ):
            raise ValueError("one finite real density per edge per input required")
        g = raw.reshape(self.sectors, -1)
        g = g - g.mean(axis=0)
        if np.any(np.linalg.norm(g, axis=0) < 1e-13):
            raise ValueError("zero drive after balancing")
        rhs = np.zeros((len(self.z), g.shape[1]))
        rhs[: self.sectors] = (g + np.roll(g, 1, axis=0)) * (self.edge_length / 2)
        fieldvals, err = _solve(self.bulk(field), rhs)
        ports = rhs.T @ fieldvals
        return (ports + ports.T) / 2, err

    def compare(self, a, b, contact=0.08, harmonics=8):
        """Only the Fourier test space on this mesh enters the denominator."""
        if type(harmonics) is not int or not 1 <= harmonics < self.sectors // 2:
            raise ValueError("keep at least one order below the grid Nyquist limit")
        a, b = map(self.tensors, (a, b))
        gap = b - a
        if np.min(np.linalg.eigvalsh(gap)) < -1e-12:
            raise ValueError("comparison requires an ordered pair")
        ang = self.edge_angles[:, None] * np.arange(1, harmonics + 1)
        f = np.column_stack([np.cos(ang), np.sin(ang)])
        (base, r0), (before, r1), (after, r2) = [self.neumann(field, f) for field in (1.0, a, b)]
        eig = eigvalsh(before - after, base)
        if eig[0] < -2e-8:
            raise ArithmeticError("negative eigenvalue in ordered experiment")
        least = float(np.linalg.eigvalsh(a)[:, 0].min())
        largest = float(np.linalg.eigvalsh(b)[:, 1].max())
        records = []
        residuals = [r0, r1, r2]
        for i in (0, 1):
            old, grad, err = self.pair(a, i, contact, packed=True)
            new, _, err2 = self.pair(b, i, contact, packed=True)
            residuals.extend([err, err2])
            upper = float(self.area @ np.einsum("ti,tij,tj->t", grad, gap, grad))
            lower = upper * least / largest
            if not lower - 2e-8 <= old - new <= upper + 2e-8:
                raise ArithmeticError("power inequality")
            records.append(dict(before=old, after=new, change=old - new, lower=lower, upper=upper))
        return dict(
            triangles=len(self.tri),
            powers=records,
            harmonics=harmonics,
            max_relative_residual=max(residuals),
            ideal_subspace=float(eig[-1]),
        )
