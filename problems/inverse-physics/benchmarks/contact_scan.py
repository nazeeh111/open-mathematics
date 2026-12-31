"""Recover a contact profile and disk information from scalar strip scans.

The data use several independent flux panels under each switching site.
The inverse makes the deliberately imperfect one-flux-per-site assumption.
"""

import json
from pathlib import Path

import numpy as np
from scipy.linalg import cho_factor, cho_solve
from scipy.optimize import least_squares

from inverse_physics.eit import Disk, PanelTank, balanced, voltage_coefficients
from inverse_physics.strip import menu, recover


def kernel(lab, disks):
    delta = voltage_coefficients(disks, lab.f, 16, correction_only=True)
    return (
        lab.kernel
        - np.eye(len(lab.kernel)) * (lab.contact[0] / lab.width)
        + np.pi * (lab.f.conj().T @ delta).real
    )


def scan(n, refine, disk, z, a):
    # Two metal arcs with fixed potentials. Current density can vary
    # within a switched region. Terminal power at unit current is reciprocal
    # to total current at unit voltage.
    lab = PanelTank(2, n // 2 * refine, 0.70, contact=1.0, modes=4096, correction=88)
    q = kernel(lab, [disk])
    p = lab.collect
    y = []
    for switch in menu(n, n // 2):
        profile = z.copy()
        if switch:
            i, j = switch
            profile[i:j] += a
        system = q + np.diag(np.repeat(profile, refine) / lab.width)
        terminal = p.T @ cho_solve(cho_factor(system), p)
        unit = np.linalg.solve(terminal, [1.0, -1.0])
        y.append(float(unit[0] - unit[1]))
    return y


def estimate(n, readings, a):
    lab = PanelTank(2, n // 2, 0.7, contact=1.0, modes=3200, correction=64)
    h = lab.width
    G, _ = recover(n, n // 2, a / h, readings)
    P = balanced(n)
    resistance = np.linalg.pinv(G, rcond=1.0e-9, hermitian=True)
    water = lab.kernel - np.eye(n) / h
    diff = resistance - P @ water @ P
    # Three neighboring pair differences cancel both other contacts exactly
    # in the site model. Interior fields only enter as smooth residuals.
    z = []
    for i in range(n):
        side = (i // (n // 2)) * (n // 2)
        j, k = sorted([j for j in range(side, side + n // 2) if j != i], key=lambda x: abs(x - i))[
            :2
        ]
        z.append(h * (diff[i, i] - diff[i, j] - diff[i, k] + diff[j, k]))
    z = np.asarray(z)
    recovered = diff - P @ np.diag(z / h) @ P

    def predict(v):
        x, y, r = v
        disk = Disk(complex(x, y), r, 2.0)
        return P @ (kernel(lab, [disk]) - water) @ P

    def residual(v):
        return (predict(v) - recovered).ravel()

    fit = least_squares(
        residual,
        [0.0, 0.0, 0.18],
        bounds=([-0.42, -0.42, 0.03], [0.42, 0.42, 0.34]),
        ftol=1.0e-10,
        gtol=1.0e-10,
        xtol=1.0e-10,
    )
    return z, recovered, fit.x, predict


def run():
    disk = Disk(0.18 - 0.163j, 0.213, 2.0)
    truth = [disk.center.real, disk.center.imag, disk.radius]
    a = 0.62
    rows = []
    for n in [8, 12, 16, 24, 32]:
        t = np.arange(n)
        z = (
            0.68
            + 0.09 * np.sin(2 * np.pi * (t + 0.3) / n)
            + 0.05 * np.cos(6 * np.pi * (t + 0.3) / n)
        )
        for refine in [1, 4]:
            readings = scan(n, refine, disk, z, a)
            row = dict(n=n, panels_per_site=refine, count=len(readings))
            try:
                contacts, estimate_map, fit, predict = estimate(n, readings, a)
                expected = predict(truth)
                row.update(
                    dict(
                        contact_max=float(np.max(abs(contacts - z))),
                        signal_error=float(
                            np.linalg.norm(estimate_map - expected) / np.linalg.norm(expected)
                        ),
                        fit=fit.tolist(),
                        center_error=float(np.linalg.norm(fit[:2] - truth[:2])),
                        radius_error=float(abs(fit[2] - truth[2])),
                    )
                )
                print(row, flush=True)
                if n == 16 and refine == 4:
                    row.update(
                        dict(
                            true_contacts=z.tolist(),
                            estimated_contacts=contacts.tolist(),
                            powers=readings,
                        )
                    )
            except (ValueError, np.linalg.LinAlgError) as exc:
                row.update(dict(error=str(exc)))
                print(row, flush=True)
            rows.append(row)
    return dict(
        disclaimer="Synthetic Galerkin scan. Exact count applies to site networks. The finer forward runs are tests of model discrepancy.",
        true_center_and_radius=truth,
        conductivity=3.0,
        contact_increment=a,
        arc_coverage=0.7,
        experiments=rows,
    )


if __name__ == "__main__":
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(run(), indent=2, allow_nan=False) + "\n"
    )
