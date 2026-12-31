"""Two-current test on multiple off-center disks with independent PDE data."""

import json
from pathlib import Path

import numpy as np
from scipy.sparse.linalg import splu

from inverse_physics.fem import FiniteTank
from inverse_physics.fourier import (
    Disk,
    drive,
    fit_single,
    leakage,
    multipoles,
    single_trace,
)


def continuum_fem(disks, rings, n=20):
    tank = FiniteTank(count=16, rings=rings, arcs=24, fitted=disks, seed=771)
    k = len(tank.points)
    m = 16 * 24
    angles = 2 * np.pi * np.arange(m) / m
    design = np.exp(1j * angles[:, None] * np.arange(1, n + 1))
    currents = 2 * np.pi / m * (design @ drive(n)).real
    rhs = np.zeros((k, 2))
    rhs[:m] = currents - currents.mean(axis=0)

    def solve(sig):
        mat = tank._assemble(tank.tri, tank.local * sig[:, None, None])[:k, :k]
        # Eliminate a single interior reference, then ignore the constant trace.
        y = splu(mat[:-1, :-1]).solve(rhs[:-1])
        return 2 / m * (design.conj().T @ y[:m])

    sig = np.ones(len(tank.tri))
    bg = solve(sig)
    for d in disks:
        sig[abs(tank.center - d.center) < d.radius] += d.contrast
    # Subtract and replace homogeneous polygon reference.
    return leakage((solve(sig) - bg) + drive(n) / np.arange(1, n + 1)[:, None])


def run():
    set_ = [
        [Disk(0.24 - 0.18j, 0.21, 1.5)],
        [Disk(-0.21 + 0.27j, 0.19, -0.65)],
        [Disk(-0.26 - 0.14j, 0.155, 2.0), Disk(0.27 + 0.21j, 0.12, 1.4)],
        [
            Disk(-0.42 + 0.02j, 0.14, 1.4),
            Disk(0.14 + 0.32j, 0.15, -0.51),
            Disk(0.35 - 0.24j, 0.16, 0.6),
        ],
    ]
    out = []
    for j, ds in enumerate(set_):
        exact_pos, exact_neg = multipoles(ds, n=52, order=22)
        rec = {
            "disks": [[d.center.real, d.center.imag, d.radius, 1 + d.contrast] for d in ds],
            "spectral_negative_norm": float(np.linalg.norm(exact_neg)),
            "refinements": [],
        }
        if len(ds) == 1:
            direct, tail = single_trace(ds[0], n=32, grid=256)
            rec["two_formulas_max_defect"] = float(np.max(abs(direct - exact_pos[:32])))
            assert rec["two_formulas_max_defect"] < 1e-11
        for n in [19, 43, 66]:
            p, b = continuum_fem(ds, n)
            fit = fit_single(p, b)
            fit.update(
                rings=n,
                max_mode_defect=float(np.max(abs(p - exact_pos[: len(p)]))),
                negative_norm=float(np.linalg.norm(b)),
            )
            rec["refinements"].append(fit)
        print(j + 1, rec["refinements"][-1], flush=True)
        out.append(rec)
    return out


if __name__ == "__main__":
    Path(__file__).with_suffix(".json").write_text(json.dumps(run(), indent=2) + "\n")
