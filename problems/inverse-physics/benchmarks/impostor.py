"""Continue a disk into different walls matching a finite list of angles.

The iteration uses a layer-potential residual and a separately implemented
point-source shape Jacobian. The final check uses independent integer enclosures of
the trial solutions. See proofs/twins.py.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

import numpy as np
from scipy import linalg, special

from inverse_physics.layers import far_field
from inverse_physics.maps import _velocities, budget, source_model, wall
from inverse_physics.waves import ball


def analytic(k, angle, receivers, radius):
    return ball(
        k, radius, [np.cos(angle), np.sin(angle)], np.c_[np.cos(receivers), np.sin(receivers)]
    )[0]


def gradient(k, angle, angles, v, order):
    _, d, _ = source_model(k, angle, angles, v, order=order)
    return np.vstack([d.real, d.imag])


def real(z):
    return np.r_[z.real, z.imag]


def match(k, angle, radius, angles, *, degree=6, step=0.025, moves=5, order=64, size=96):
    """March in a low-curvature tangent direction, projecting after every step."""
    v = np.zeros(3 + 2 * degree)
    v[2] = radius
    target = analytic(k, angle, angles, radius)
    first = gradient(k, angle, angles, v, order)
    _, sv, rows = np.linalg.svd(first, full_matrices=True)
    null = rows[len(sv) :]
    assert sv[-1] > 1e-9 and len(null) > 0
    weight = np.r_[1, 1, 1, np.repeat(np.arange(2, degree + 2), 2) ** 4]
    _, basis = np.linalg.eigh((null * weight) @ null.T)
    h = basis[:, 0] @ null
    if h[np.argmax(abs(h))] < 0:
        h = -h
    hist = []
    for i in range(moves):
        pred = v + step * h
        q = pred
        norm = 1e12
        for j in range(18):
            y, solve = far_field(k, angle, angles, [wall(q, size)])
            r = real(y - target)
            if np.linalg.norm(r) < 2.0e-13:
                break
            if np.linalg.norm(r) > norm * 1.03:
                return hist
            norm = np.linalg.norm(r)
            A = gradient(k, angle, angles, q, order)
            delta = np.linalg.lstsq(np.vstack([A, h]), np.r_[r, h @ (q - pred)], rcond=1e-11)[0]
            q = q - delta
            if q[2] <= 0 or budget(q) > 0.605:
                return hist
        else:
            return hist
        z, d, dd = wall(q, 2048)
        hist.append(
            dict(
                vector=q.tolist(),
                iterations=j,
                discrepancy=float(np.linalg.norm(r)),
                radial=float(max(abs(abs(z) - radius))),
                curvature=float(np.min((d.conj() * dd).imag / abs(d) ** 3)),
                budget=budget(q),
            )
        )
        v = q
    return hist


k = 3.5
ang = 0.0
rc = np.deg2rad([20, 75, 145, 235])
disk = analytic(k, ang, rc, 0.8)
f0 = np.exp(1j * np.pi / 4) / np.sqrt(8 * np.pi * k)


def check(v, rho, n, save=None):
    aa = v.copy()
    aa[2] *= rho
    for j in range(1, len(v) // 2):
        aa[1 + 2 * j : 3 + 2 * j] /= rho**j
    src = wall(aa, n)[0]
    x = wall(v, 2 * n)[0]
    f = f0 * np.exp(-1j * k * (np.exp(-1j * rc[:, None]) * src).real)

    def mat(x):
        return 0.25j * special.hankel1(0, k * abs(x[:, None] - src))

    def en(x):
        return np.exp(1j * k * x.real)

    def deriv(x, c):
        dist = abs(x[:, None] - src)
        dm = (-0.25j * k * special.hankel1(1, k * dist) / dist) * c
        return np.c_[
            np.sum(dm * (x[:, None] - src).real, axis=1) + 1j * k * en(x),
            np.sum(dm * (x[:, None] - src).imag, axis=1),
        ]

    G = mat(x)
    inv = linalg.pinv(G, rtol=2.0e-15)

    # more accurate residual by iterative refinement
    def solve(y):
        c = inv @ y
        return c + inv @ (y - G @ c)

    c = solve(-en(x))
    m = 2 * n + 13
    z = wall(v, m)[0]
    Gz = mat(z)
    Z = Gz @ c + en(z)
    if len(v) > 3:
        vel = _velocities(len(x), (len(v) - 3) // 2)
        dq = deriv(x, c)
        C = solve(-(dq[:, 0, None] * vel.real + dq[:, 1, None] * vel.imag))
        A = f @ C
        J = np.vstack([A.real, A.imag])
        D = np.linalg.pinv(J)
        C = C @ D
        h = _velocities(m, (len(v) - 3) // 2) @ D
        grad = deriv(z, c)
        dc = Gz @ C + grad[:, 0, None] * h.real + grad[:, 1, None] * h.imag
        print(
            rho,
            n,
            "masses",
            "%.3g" % abs(c).sum(),
            "%.3g" % abs(C).sum(),
            "right",
            round(np.linalg.norm(D), 3),
            "velocity",
            round(abs(h).sum(axis=1).max(), 3),
            "mindist",
            round(abs(z[:, None] - src).min(), 3),
            "r0",
            "%.2g" % max(abs(Z)),
            "r1",
            "%.3g" % np.max(np.sum(abs(dc), axis=1)),
            "diff",
            "%.3g" % max(abs(f @ c - disk)),
            flush=True,
        )
    else:
        D = np.zeros((len(v), 0))
        C = np.zeros((len(c), 0), complex)
        print("disk", n, "%.3g" % abs(c).sum(), max(abs(Z)), max(abs(f @ c - disk)))
    if save is not None:
        save.append(
            dict(
                parameters=[str(float(a)) for a in v],
                source_radius=str(rho),
                shifts=[[str(float(d)) for d in row] for row in D],
                strengths=[
                    [[str(float(w.real)), str(float(w.imag))] for w in row] for row in np.c_[c, C]
                ],
            )
        )


def build(out, *, refit=False):
    if refit:
        history = match(k, ang, 0.8, rc, moves=4)
        if len(history) != 4:
            raise RuntimeError("shape iteration did not reach the fourth step")
        v = np.array(history[-1]["vector"])
    else:
        v = np.array(json.loads((Path(__file__).parent / "twin-wall.json").read_text()), float)
    data = []
    check(np.array([0.0, 0.0, 0.8]), 0.7, 108, data)
    check(v, 0.74, 120, data)
    out.write_text(json.dumps(dict(disk=data[0], rival=data[1]), indent=1) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--refit",
        action="store_true",
        help="regenerate the proposed wall instead of using the archived coefficients",
    )
    parser.add_argument("--output", type=Path, default=Path("work/rebuilt-twins.json"))
    args = parser.parse_args()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    build(args.output, refit=args.refit)
    print("Candidate coefficients:", args.output)
    print("Check the resulting certificate with proofs/twins.py before use.")


if __name__ == "__main__":
    main()
