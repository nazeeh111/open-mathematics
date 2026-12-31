"""Independent MFS solver for the translated acoustic probe placements.

No cylindrical scattering coefficients or Graf matrices are imported. Source
radii and fitting grids are fixed separately. Backscatter is read from sources.
"""

import json
from pathlib import Path

import numpy as np
from scipy.linalg import lstsq
from scipy.special import hankel1


def unit(n, phase):
    return np.exp((2j * np.pi / n) * (np.arange(n) + phase))


def field(x, y, k, normal=None):
    z = x[:, None] - y[None, :]
    d = np.abs(z)
    if normal is None:
        return hankel1(0, k * d)
    return -k * hankel1(1, k * d) * (normal[:, None].conjugate() * z).real / d


def scatter(c, x, r=0.42, rho=0.145, k=3.5, a=7.0, m=40, n=26, testing=False):
    if not (abs(c - x) > r + rho and 0 < a < k * k):
        raise ValueError("invalid fixture")
    b = np.sqrt(k * k - a)
    y = np.r_[c + 0.52 * r * unit(m, 0.26), x + 0.47 * rho * unit(n, 0.54)]
    z = x + 2.16 * rho * unit(n, 0.38)

    def system(l1, l2, angle):
        wall = c + r * unit(l1, angle)
        nh = unit(l2, angle + 0.131)
        probe = x + rho * nh
        disk = field(wall, y, k)
        B = field(probe, y, k)
        C = field(probe, z, b)
        Bp = field(probe, y, k, nh)
        Cp = field(probe, z, b, nh)
        mat = np.block([[disk, np.zeros((len(wall), n))], [B, -C], [rho * Bp, -rho * Cp]])
        plane = np.exp(1j * k * probe.real)
        rhs = -np.r_[np.exp(1j * k * wall.real), plane, rho * 1j * k * nh.real * plane]
        return mat, rhs

    coeff, _, rank, s = lstsq(*system(2 * m + 3, 2 * n + 1, 0.09), cond=1.0e-13)
    obs = (
        np.sqrt(2 / (np.pi * k))
        * np.exp(-0.25j * np.pi)
        * np.exp(1j * k * y.real)
        @ coeff[: len(y)]
    )
    info = {}
    if testing:
        M, v = system(163, 177, 0.451)
        info = dict(
            rank=int(rank),
            condition=float(s[0] / s[rank - 1]),
            max_residual=float(np.max(abs(M @ coeff - v))),
        )
    return complex(obs), info


def run():
    data = json.loads(Path(__file__).with_name("probe.json").read_text())["plane"]
    rows = []
    for record in data["placements"]:
        i = record["index"]
        x = 1.65 * np.exp(1j * i * np.pi / 60)
        cases = [
            scatter(complex(*c), x, testing=(i % 20 == 0 or i == data["best"]["index"]))
            for c in data["centers"]
        ]
        measured = [abs(z) ** 2 for z, _ in cases]
        rows.append(dict(index=i, values=measured, tests=[q for _, q in cases if q]))
        if i % 30 == 0:
            print(
                "angle",
                3 * i,
                measured,
                max(abs(np.array(measured) - record["readings"])),
                flush=True,
            )
    errors = [
        max(abs(np.array(x["values"]) - y["readings"])) for x, y in zip(rows, data["placements"])
    ]
    best = data["best"]["index"]
    residual = max(t["max_residual"] for row in rows for t in row["tests"])
    record = dict(
        placements=rows,
        maximum_gap=float(max(errors)),
        max_holdout_residual=residual,
        selected_index=best,
        best_gap_measured=float(abs(np.diff(rows[best]["values"])[0])),
    )
    print({k: v for k, v in record.items() if k != "placements"})
    assert max(errors) < 2.0e-7 and residual < 5.0e-5
    return record


if __name__ == "__main__":
    Path(__file__).with_suffix(".json").write_text(json.dumps(run(), indent=2) + "\n")
