"""Change topology in an independent finite model and match its entire electrode map."""

import json
from pathlib import Path

import numpy as np
from scipy.linalg import helmert

from inverse_physics.fem import FiniteTank

ROOT = Path(__file__).resolve().parents[1]


def run(rings=47, peak=0.002):
    tank = FiniteTank(count=4, rings=rings, arcs=40, contact=0.07, seed=263)
    z = tank.center
    x, y = z.real, z.imag
    base = ((abs(z + 0.31) < 0.26) | (abs(z - 0.31) < 0.26)) * 0.72
    patch = abs(z + 0.31) < 0.247
    neck = ((abs(y) < 0.03) & (abs(x) < 0.105)).astype(float) * peak
    moment = np.array([tank.area, tank.area * x, tank.area * y])
    orig = tank.response(conductivity=lambda _: 1 + base)
    basis = helmert(4).T
    idx = np.triu_indices(3)

    def state(sig):
        r, u, defect = tank.response(conductivity=lambda _: 1 + sig, return_fields=True)
        vals = (u @ basis)[tank.tri[patch]]
        grad = -np.einsum("ndk,nde,nel->kln", vals, tank.local[patch], vals)[idx]
        jac = np.vstack([grad, moment[:, patch]])
        f = np.r_[(basis.T @ (r - orig) @ basis)[idx], moment @ (sig - base)]
        return f, jac, r, defect

    sig = base + neck
    residuals = []
    defects = []
    for step in range(12):
        f, jac, r, defect = state(sig)
        defects.append(defect)
        residuals.append(float(np.linalg.norm(r - orig)))
        if np.max(abs(f)) < 1e-12:
            break
        inc, _, rank, _ = np.linalg.lstsq(jac, -f, rcond=1e-12)
        if rank != 9:
            raise ArithmeticError("lost rank in patch")
        sig[patch] += inc
        if sig[patch].min() <= 0.02:
            raise ArithmeticError(("bridge too large", sig[patch].min()))
    if np.max(abs(f)) >= 1e-12:
        raise ArithmeticError("nonlinear solve failed")
    other = FiniteTank(count=8, rings=rings, arcs=20, contact=0.07, seed=263)
    if not np.allclose(other.center, z, atol=1e-13):
        raise ArithmeticError("mesh mismatch between arrays")
    extra = other.response(conductivity=lambda _: 1 + sig) - other.response(
        conductivity=lambda _: 1 + base
    )

    def components(data):
        from scipy.sparse import coo_matrix
        from scipy.sparse.csgraph import connected_components

        ids = np.flatnonzero(data > 0)
        edge_index = {}
        edges = []
        for i, tri in enumerate(tank.tri[ids]):
            for k in range(3):
                key = tuple(sorted((tri[k], tri[k - 1])))
                if key in edge_index:
                    edges.append([i, edge_index[key]])
                edge_index[key] = i
        graph = coo_matrix((np.ones(len(edges)), np.array(edges).T), shape=(len(ids),) * 2)
        return int(connected_components(graph, directed=False, return_labels=False))

    counts = list(map(components, (base, sig)))
    if counts != [2, 1]:
        raise ArithmeticError("wrong count of edge-connected triangle components")
    result = {
        "scope": "same finite triangle mesh, numerical compensation, known contacts",
        "rings": rings,
        "elements": len(x),
        "bridge_contrast": peak,
        "components_by_shared_edges": counts,
        "electrodes": 4,
        "operator_residual_frobenius": residuals,
        "max_pde_residual": max(defects),
        "mass_first_moment_defects": (moment @ (sig - base)).tolist(),
        "min_patch_contrast": float(sig[patch].min()),
        "max_patch_adjustment": float(np.max(abs(sig[patch] - base[patch]))),
        "unknown_elements": int(sum(patch)),
        "jacobian_rank": int(np.linalg.matrix_rank(jac)),
        "extra_8_electrode_operator_norm": float(np.linalg.norm(extra, 2)),
    }
    return result


if __name__ == "__main__":
    meta = run()
    Path(__file__).with_suffix(".json").write_text(json.dumps(meta, indent=2) + "\n")
    print(meta)
