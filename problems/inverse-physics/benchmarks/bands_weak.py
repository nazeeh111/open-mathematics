"""Independent Galerkin check on the two-band tank.

The complete nonlinear variational equation is solved in a polar basis.
Jacobi evaluation kernels generate the material without monomial residues.
The exterior annulus is eliminated analytically. Small changes are solved
for directly to avoid subtracting two order-one voltages in binary64.
"""

import argparse
import json
from fractions import Fraction as F
from math import comb
from pathlib import Path

import numpy as np
from scipy.linalg import solve
from scipy.special import eval_jacobi, roots_legendre

from inverse_physics.band_solver import PowerSeries

BASE = Path(__file__).resolve().parent
R = 0.75
ALPHA = 1.0e-11
G = ALPHA * R**6


def trans(m):
    return 2 / (3 + R ** (2 * m))


def basis(m, K, t):
    """Regular harmonic lift and bubbles vanishing on the interface."""
    s = t * t
    f = []
    d = []
    if m:
        f.append(t**m)
        d.append(m * t ** (m - 1))
    for k in range(K):
        p = eval_jacobi(k, 1, m, 2 * s - 1)
        dp = 0 if not k else (k + m + 2) * eval_jacobi(k - 1, 2, m + 1, 2 * s - 1)
        f.append(t**m * (1 - s) * p)
        d.append(t ** (m - 1) * (m * (1 - s) * p + 2 * s * ((1 - s) * dp - p)))
    return np.array(d), m * np.array(f) / t


def material(j, t):
    # Reproduction at zero for the weight s^j on the unit interval.
    s = t * t
    v = sum(
        (2 * k + j + 1) * (-1) ** k * comb(k + j, k) * eval_jacobi(k, 0, j, 2 * s - 1)
        for k in range(5)
    )
    return 2 * R ** (4 - j) * t**j * v / (trans(1) * trans(j + 1))


def gallery(M, K, Q, count):
    pts, weights = roots_legendre(Q)
    t = (pts + 1) / 2
    w = weights * t / 2
    modes = [basis(j, K, t) for j in range(M + 1)]
    dim = sum(len(d) for d, b in modes)
    ref = np.zeros((dim, dim))
    matrices = np.zeros((4, dim, dim))
    incident = np.zeros((dim, count))
    slices = [slice(0, K)] + [
        slice(K + (j - 1) * (K + 1), K + j * (K + 1)) for j in range(1, M + 1)
    ]
    for j, (d, b) in enumerate(modes):
        sj = slices[j]
        gram = (d * w) @ d.T + (b * w) @ b.T
        ref[sj, sj] = (2 if j else 4) * gram
        if j:
            ref[sj.start, sj.start] += j * (1 - R ** (2 * j)) / (1 + R ** (2 * j))
            if j <= count:
                incident[sj.start, j - 1] = trans(j) * R**j / j
    for j in range(1, 5):
        wt = w * material(j, t) / 2
        for l, (a, b) in enumerate(modes):
            for m, (c, d) in enumerate(modes):
                i1 = int(abs(l - m) == j)
                i2 = int(l + m == j)
                if i1 + i2:
                    matrices[j - 1, slices[l], slices[m]] = (i1 + i2) * ((a * wt) @ c.T) + (
                        i1 - i2
                    ) * ((b * wt) @ d.T)
    scale = 1 / np.sqrt(np.diag(ref))
    mats = matrices * scale[:, None] * scale[None, :]
    ref = ref * scale[:, None] * scale[None, :]
    inc = incident / scale[:, None]

    def solve_for(x):
        prop = ALPHA * np.einsum("j,jkl->kl", np.asarray(x, float), mats)
        system = ref + prop
        rhs = prop @ inc
        change = solve(system, -rhs, assume_a="pos")
        value = rhs.T @ (inc + change) / G
        residual = np.linalg.norm(system @ change + rhs) / np.linalg.norm(rhs)
        return value, float(residual)

    return solve_for


def cases():
    # The two exact witnesses, off-axis settings in each band and
    # inputs occupying both bands (outside the two-class promise).
    return [
        (0, 1, 0, 0),
        (0, 0, 0, 1),
        (F(3, 5), -F(4, 5), 0, 0),
        (0, 0, F(-7, 25), F(24, 25)),
        (F(1, 2), F(1, 2), F(-1, 2), F(1, 2)),
        (F(-2, 7), F(3, 7), F(4, 7), F(-4, 7)),
    ]


def run():
    small = (12, 9, 43)
    large = (19, 15, 64)
    methods = [gallery(*par, 11) for par in (small, large)]
    out = []
    for x in cases():
        exact = PowerSeries.for_world(x, order=2)
        matrix = np.array(
            [
                [
                    float(sum(a[j][k] for a in exact.terms) / F(729, 409600000000000))
                    for k in range(5)
                ]
                for j in range(5)
            ]
        )
        (a, ra), (b, rb) = [method(x) for method in methods]
        assert matrix[0, 0] < 1e-6
        gap = float(np.linalg.norm(matrix - b[:5, :5], 2))
        assert gap < 3e-9, (x, gap)
        leakage = float(np.linalg.norm(b[5:, 5:], 2))
        mixing = float(np.linalg.norm(b[5:, :5], 2))
        assert leakage < 0.068 and mixing < 0.000045
        out.append(
            dict(
                x=list(map(str, x)),
                normalized=b.tolist(),
                reference=matrix.tolist(),
                discretization_gap=float(np.linalg.norm(a - b, 2)),
                formula_gap=gap,
                leakage=leakage,
                low_high_coupling=mixing,
                scaled_residual=max(ra, rb),
                reciprocity=float(np.linalg.norm(b - b.T, 2)),
            )
        )
        print(
            tuple(map(str, x)),
            {k: v for k, v in out[-1].items() if isinstance(v, float)},
            flush=True,
        )
    return dict(
        resolutions=[small, large],
        units="Gamma",
        rows=out,
        specification="Angular order, radial bubble count, Gauss order. Matrix on eleven cosine drives normalized in L2.",
        scope="Shared circular geometry with independent polynomial generation and variational solve. Two cases outside the band promise.",
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = run()
    if args.write:
        (BASE / "bands_weak.json").write_text(json.dumps(data, indent=2, allow_nan=False) + "\n")
