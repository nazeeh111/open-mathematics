"""Physical-arclength measurements simulated with external logarithmic sources
and independently with a finite-element mesh. Invert by analytic continuation
of the voltage curve and integration of an outer derivative.
"""

import json
from pathlib import Path

import numpy as np
from scipy.interpolate import CubicSpline
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import splu

from inverse_physics.fem import mesh
from inverse_physics.wall import recover

TAU = 2 * np.pi
# Polar radii, deliberately not coefficients in conformal angle.
CASES = {
    "pear": ((2, 0.122, 0.7), (3, -0.084, -0.84), (4, 0.030, 1.15)),
    "cove": ((2, 0.114, -1.1), (4, -0.044, 1.34), (7, 0.019, 0.32)),
    "six": ((6, 0.046, 0.0), (3, 0.043, 1.45)),
}


class Body:
    def __init__(self, modes):
        self.modes = modes
        self.scale = 1
        phi = np.linspace(0, TAU, 32769)
        speed = self.speed(phi)
        distance = np.r_[0.0, np.cumsum((speed[:-1] + speed[1:]) * np.pi / (len(phi) - 1))]
        self.scale = TAU / distance[-1]
        distance *= self.scale
        self.arc = CubicSpline(phi, distance)
        self.where = CubicSpline(distance, phi)
        self.area = float(np.pi * self.scale**2 * (1 + sum(a * a / 2 for _, a, _ in modes)))

    def radius(self, phi):
        return self.scale * (1 + sum(a * np.cos(k * phi + t) for k, a, t in self.modes))

    def dr(self, phi):
        return -self.scale * sum(k * a * np.sin(k * phi + t) for k, a, t in self.modes)

    def speed(self, phi):
        return np.hypot(self.radius(phi), self.dr(phi))

    def point(self, phi):
        return self.radius(phi) * np.exp(1j * phi)

    def normal(self, phi):
        return (self.radius(phi) - 1j * self.dr(phi)) * np.exp(1j * phi) / self.speed(phi)

    def samples(self, n):
        return self.point(self.where(np.arange(n) * (TAU / n)))


def sources(body, n=192, lift=0.125):
    phi = np.arange(n) * TAU / n
    poles = body.point(phi) + lift * body.normal(phi)
    if np.min(np.abs(poles) - body.radius(np.angle(poles))) <= 0:
        raise ValueError("source inside body")

    def normal_matrix(t):
        return np.real(body.normal(t)[:, None] / (body.point(t)[:, None] - poles))

    train = (np.arange(4 * n) + 0.16) * TAU / (4 * n)
    a = normal_matrix(train)
    y = -np.sin(body.arc(train))
    x, _, rank, _ = np.linalg.lstsq(a, y, rcond=1.0e-13)
    val = (np.arange(7 * n) + 0.327) * TAU / (7 * n)
    defect = np.max(abs(normal_matrix(val) @ x + np.sin(body.arc(val))))

    def read(m):
        trace = np.log(abs(body.samples(m)[:, None] - poles)) @ x
        return trace - trace.mean()

    return read, float(defect), int(rank)


def triangles(body, rings=56, arcs=384, seed=607):
    z, cells = mesh(2, rings, seed, 0.0, arcs)
    # Coordinate deformation of actual physical vertices, separate from the
    # source collocation. The mesh need not be conformal.
    z *= body.scale + abs(z) ** 3 * (body.radius(np.angle(z)) - body.scale)
    y = z[cells]
    area = ((y[:, 1] - y[:, 0]).conj() * (y[:, 2] - y[:, 0])).imag / 2
    if np.min(area) <= 0:
        raise ValueError("inverted physical triangle")
    edge = np.roll(y, 1, axis=1) - np.roll(y, -1, axis=1)
    k = (edge[:, :, None] * edge[:, None, :].conj()).real / (4 * area[:, None, None])
    i = np.broadcast_to(cells[:, :, None], k.shape).ravel()
    j = np.broadcast_to(cells[:, None, :], k.shape).ravel()
    stiffness = coo_matrix((k.ravel(), (i, j)), shape=(len(z), len(z))).tocsc()
    wall = z[: 2 * arcs]
    lengths = abs(np.roll(wall, -1) - wall)
    ts = np.r_[0.0, np.cumsum(lengths)]
    ts *= TAU / ts[-1]
    load = np.zeros(len(z))
    # Integrate linearly interpolated test functions against the drive.
    nodes, weights = np.polynomial.legendre.leggauss(4)
    for t, w in zip((nodes + 1) / 2, weights / 2):
        flux = -np.sin(ts[:-1] + t * np.diff(ts)) * w * lengths
        load[: len(wall)] += (1 - t) * flux + t * np.roll(flux, 1)
    if abs(load.sum()) > 1.0e-10:
        raise ValueError("unbalanced current")
    u = np.r_[splu(stiffness[:-1, :-1]).solve(load[:-1]), 0.0]
    err = np.linalg.norm(stiffness @ u - load)

    def read(m):
        trace = np.interp(np.arange(m) * TAU / m, ts, np.r_[u[: len(wall)], u[0]])
        return trace - trace.mean()

    return read, float(err), float(sum(area))


def compare(body, result, show=False):
    truth = body.samples(len(result.boundary))
    truth -= truth.mean()
    shift = np.vdot(result.boundary, truth)
    estimate = result.boundary * (shift / abs(shift))
    e = abs(estimate - truth)
    rec = dict(
        area=result.area,
        area_error=float(abs(result.area - body.area)),
        mean_error=float(np.mean(e)),
        max_error=float(np.max(e)),
        iterations=result.iterations,
        analytic_residual=result.residual,
        min_derivative=result.min_real_derivative,
    )
    if show:
        for key, data in [("truth", truth), ("estimate", estimate)]:
            rec[key] = np.stack([data.real, data.imag], axis=-1).round(9).tolist()
    return rec


def run():
    out = {}
    for name, modes in CASES.items():
        body = Body(modes)
        scan, defect, rank = sources(body)
        rows = []
        print(name, body.area, defect, rank, flush=True)
        for m in [12, 24, 48, 96, 192]:
            voltage = scan(m)
            row = compare(body, recover(voltage), show=True)
            row.update(count=m, voltages=voltage.tolist())
            rows.append(row)
            print("   ", m, row["area_error"], row["mean_error"], flush=True)
        independent = []
        for rings in (28, 56, 100):
            read, resid, area = triangles(body, rings, arcs=rings * 4)
            vs = read(96)
            row = compare(body, recover(vs, cutoff=21), show=(rings == 100))
            row.update(
                rings=rings,
                trace_disagreement=float(np.max(abs(vs - scan(96)))),
                mesh_area=area,
                residual=resid,
                voltages=vs.tolist(),
            )
            independent.append(row)
            print("  FEM", rings, row["trace_disagreement"], row["area_error"], flush=True)
        noises = []
        rng = np.random.default_rng(9327)
        for eps in (1.0e-5, 5.0e-4, 0.002):
            trials = []
            for _ in range(12):
                v = scan(96) + eps * rng.uniform(-1, 1, 96)
                trials.append(compare(body, recover(v, cutoff=16)))
            noises.append(
                dict(
                    eps=eps,
                    median_error=float(np.median([x["area_error"] for x in trials])),
                    worst_error=max(x["area_error"] for x in trials),
                )
            )
        out[name] = dict(
            area=body.area,
            modes=modes,
            collocation_rank=rank,
            withheld_normal_defect=defect,
            series=rows,
            fem=independent,
            noise=noises,
        )
    return out


if __name__ == "__main__":
    results = run()
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(results, indent=2, allow_nan=False) + "\n"
    )
