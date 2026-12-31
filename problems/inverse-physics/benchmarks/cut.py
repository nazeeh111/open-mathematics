"""Constant-conductivity cut on an interface-fitted mesh with moving vertices.

The two half-polygons are translated apart. Free controls perturb the curved
parts only. Physical triangles retain exactly conductivity 3 or 1. We solve
for equality on one array and predict the difference on another.
"""

import json
from pathlib import Path

import numpy as np
from scipy.linalg import helmert
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import splu


class Cut:
    def __init__(
        self, n=96, m=20, count=4, split=True, radius=0.56, sigma=3.0, angle=0.21, power=8
    ):
        if n % (count * 4) or m % 2 or n < 32 or m < 6:
            raise ValueError("check angular and radial counts")
        self.n, self.count, self.m = n, count, m
        self.sigma, self.radius = sigma, radius
        self.split = split
        self.rot = np.exp(1j * angle)
        self.c = 0.046 - 0.033j
        self.q = 1 + power * 2
        self.L = helmert(count)
        self.picks = np.triu_indices(count - 1)
        self.nout = len(self.picks[0]) + 3
        rr = np.r_[np.linspace(0, radius, m // 2 + 1), np.linspace(radius, 1, m // 2 + 1)[1:]]
        nodes, lookup, tris, disk = [], {}, [], []
        cuts = []
        self.contours = []
        for half in range(2):
            mid = []
            for j, r in enumerate(rr):
                row = []
                for i in range(n // 2 + 1):
                    a = (i + half * n // 2) % n if j else 0
                    key = (j, a, half if (split and j < m) else 0)
                    if key not in lookup:
                        lookup[key] = len(nodes)
                        phi = 2 * np.pi * a / n
                        taper = min(1.0, (1 - r) / (1 - radius))
                        base = r * np.exp(1j * (angle + phi)) + self.c * taper
                        move = 1j * self.rot * (1 - 2 * half) * taper
                        weight = (
                            np.exp(1j * (angle + phi)) * np.sin(phi) ** 2 * min(r / radius, taper)
                        )
                        harm = phi * np.arange(1, power + 1)
                        shape = weight * np.r_[1.0, np.cos(harm), np.sin(harm)]
                        nodes.append(np.r_[base, move, shape])
                    row.append(lookup[key])
                mid.append(row)
                if j == m // 2:
                    self.contours.append(row)
                if not j:
                    last = row
                    continue
                for i in range(n // 2):
                    tris.append([last[i], row[i], row[i + 1]])
                    disk.append(j <= m // 2)
                    if j > 1:
                        tris.append([last[i], row[i + 1], last[i + 1]])
                        disk.append(j <= m // 2)
                last = row
            stripe = [row[-1] for row in mid[:0:-1]] + [row[0] for row in mid]
            cuts.append(stripe if half == 0 else stripe[::-1])
        if split:
            upper, lower = cuts
            for i in range(2 * m):
                for ids in (
                    [lower[i], lower[i + 1], upper[i + 1]],
                    [lower[i], upper[i + 1], upper[i]],
                ):
                    if len(set(ids)) == 3:
                        tris.append(ids)
                        disk.append(False)
        self.coords = np.array(nodes)
        self.tri = np.array(tris)
        self.d = np.array(disk)
        self.sig = np.where(self.d, sigma, 1.0)
        self.nn = len(nodes)
        self.size = self.nn + count
        boundary = [lookup[(m, a, 0)] for a in range(n)]
        elems, parts = [], []
        arc = n // count
        self.contact = 0.067 + 0.022 * np.cos(2 * np.pi * np.arange(count) / count + 0.43)
        for i in range(count):
            for z in range(-arc // 4, arc // 4):
                a, b = boundary[(arc * i + z) % n], boundary[(arc * i + z + 1) % n]
                elems.append([a, b, self.nn + i])
                l = abs(self.coords[a, 0] - self.coords[b, 0])
                parts.append(
                    l
                    / (6 * self.contact[i])
                    * np.array([[2.0, 1.0, -3.0], [1.0, 2.0, -3.0], [-3.0, -3.0, 6.0]])
                )
        self.fixed = self.assemble(np.array(elems), np.array(parts))
        self.rhs = np.zeros((self.size, count - 1))
        self.rhs[-count:] = self.L.T

    def assemble(self, tri, delta):
        a = np.broadcast_to(tri[:, :, None], delta.shape)
        b = np.broadcast_to(tri[:, None, :], delta.shape)
        return coo_matrix(
            (delta.ravel(), (a.ravel(), b.ravel())), shape=(self.size, self.size)
        ).tocsc()

    def solve(self, h, t, derivative=True):
        if (h > 0) != self.split or h < 0:
            raise ValueError("inconsistent gap")
        points = self.coords @ np.r_[1.0, h, t]
        z = points[self.tri]
        a, b = z[:, 1] - z[:, 0], z[:, 2] - z[:, 0]
        ar = 0.5 * (a.conj() * b).imag
        if not np.all(ar > 1.0e-15):
            raise ArithmeticError("element inversion")
        edge = np.roll(z, -1, axis=1) - np.roll(z, 1, axis=1)
        mat = (edge[:, :, None].conj() * edge[:, None, :]).real * (self.sig / (4 * ar))[
            :, None, None
        ]
        K = self.fixed + self.assemble(self.tri, mat)
        U = np.zeros_like(self.rhs)
        U[:-1] = splu(K[:-1, :-1]).solve(self.rhs[:-1])
        R = self.L @ U[-self.count :]
        mean = z.mean(axis=1)
        moment = ar[self.d] @ mean[self.d]
        Y = np.r_[R[self.picks], ar[self.d].sum(), moment.real, moment.imag]
        convex = []
        for ids in self.contours:
            x = points[ids]
            ed = np.roll(x, -1) - x
            convex.append(float((np.roll(ed, 1).conj() * ed).imag.min()))
        report = dict(
            vertices=self.nn,
            triangles=len(ar),
            wall_min_turn=min(convex),
            balanced_matrix=R.tolist(),
            area_mx_my=Y[-3:].tolist(),
            algebraic_residual=float(np.linalg.norm(K @ U - self.rhs)),
        )
        if not derivative:
            return Y, report
        modes = self.coords[:, 2:][self.tri]
        da, db = modes[:, 1] - modes[:, 0], modes[:, 2] - modes[:, 0]
        dar = 0.5 * (da.conj() * b[:, None] + a.conj()[:, None] * db).imag
        dm = dar[self.d].T @ mean[self.d] + ar[self.d] @ modes[self.d].mean(axis=1)
        e1 = np.roll(modes, -1, axis=1) - np.roll(modes, 1, axis=1)
        u = U[self.tri]
        P = np.einsum("ti,tij->tj", edge, u)
        Q = np.einsum("tid,tij->tjd", e1, u)
        G = (P[:, :, None].conj() * P[:, None, :]).real
        cross = (P[:, :, None, None].conj() * Q[:, None, :, :]).real
        dK = (
            cross
            + cross.transpose(0, 2, 1, 3)
            - G[:, :, :, None] * (dar / ar[:, None])[:, None, None, :]
        )
        dY = -np.einsum("t,tijd->ijd", self.sig / (4 * ar), dK)[self.picks]
        return Y, report, np.vstack([dY, dar[self.d].sum(axis=0), dm.real, dm.imag])


def compare(n=96, m=20, count=4, gap=0.00002, sigma=3.0, control=None):
    base = Cut(n, m, count, False, sigma=sigma)
    cut = Cut(n, m, count, True, sigma=sigma)
    t = np.zeros(base.q)
    original, initial = base.solve(0, t, False)
    unfit = cut.solve(gap / 2, t, False)[0]
    trace = []
    if control is None:
        for i in range(12):
            values, report, derivative = cut.solve(gap / 2, t)
            err = values - original
            trace.append(float(np.linalg.norm(err)))
            if trace[-1] < 3.0e-12:
                break
            order = np.r_[1, np.arange(1, (base.q + 1) // 2), np.arange(1, (base.q + 1) // 2)]
            weight = 1 / (1 + order**2)
            direction, _, rank, sv = np.linalg.lstsq(derivative * weight, err, rcond=1.0e-11)
            if rank < len(err):
                raise ArithmeticError("lost shape directions")
            t -= weight * direction
    else:
        t = np.array(control)
    values, report = cut.solve(gap / 2, t, False)
    larger = [Cut(n, m, 2 * count, s, sigma=sigma) for s in [False, True]]
    alternate = [
        lab.solve(h, v, False)[1]["balanced_matrix"]
        for lab, h, v in zip(larger, [0, gap / 2], [np.zeros(base.q), t])
    ]
    changed = np.array(alternate[1]) - alternate[0]
    eig, vec = np.linalg.eigh(changed)
    j = np.argmax(abs(eig))
    current = larger[0].L.T @ vec[:, j]
    z = cut.coords @ np.r_[1.0, gap / 2, t]
    halves = [(z[ids] - cut.c) / cut.rot for ids in cut.contours]
    sep = min(halves[0].imag.min(), -halves[1].imag.max())
    if sep <= 0 or report["wall_min_turn"] <= 0:
        raise ArithmeticError("split lost convexity or separation")
    return dict(
        n=n,
        m=m,
        count=count,
        sigma=sigma,
        gap=gap,
        controls=t.tolist(),
        iterates=trace,
        baseline=initial,
        split=report,
        topology=dict(
            minimum_halfplane_distance=float(sep),
            max_arc_motion=float(max(abs(cut.coords[:, 2:] @ t))),
        ),
        before=float(np.linalg.norm(unfit - original)),
        first_error=float(
            np.linalg.norm(np.array(report["balanced_matrix"]) - initial["balanced_matrix"])
        ),
        moment_error=float(np.linalg.norm(values[-3:] - original[-3:])),
        alternate_gap=float(abs(eig[j])),
        alternate_unit_drive=current.tolist(),
        alternate_difference=changed.tolist(),
    )


def run():
    report = []
    for n, m, gap in [(64, 14, 0.0001), (96, 20, 0.0001), (128, 28, 0.0001)]:
        row = compare(n, m, gap=gap)
        print(
            row["n"],
            row["iterates"],
            row["first_error"],
            row["alternate_gap"],
            row["split"]["wall_min_turn"],
            row["topology"],
            flush=True,
        )
        report.append(row)
    final = report[-1]
    held = []
    v = helmert(8) @ final["alternate_unit_drive"]
    for n, m in [(160, 34), (192, 42), (256, 56)]:
        row = compare(n, m, gap=final["gap"], control=final["controls"])
        row["predetermined_gap"] = float(abs(v @ np.array(row["alternate_difference"]) @ v))
        held.append(row)
        print(
            "frozen controls",
            n,
            row["first_error"],
            row["moment_error"],
            row["predetermined_gap"],
            row["split"]["wall_min_turn"],
            flush=True,
        )
    return {"independent_fits": report, "held_out_transfer": held}


if __name__ == "__main__":
    output = run()
    Path(__file__).with_suffix(".json").write_text(json.dumps(output, indent=2) + "\n")
