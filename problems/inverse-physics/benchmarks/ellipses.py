"""MFS versus Mathieu modes, held-out reconstruction and complex-angle growth.

The complex continuation supplied here by the PDE is a control for the
finite Laurent sums. Large-argument controls use the shape and exact forward
model. They are not independent measurements.
"""

import json
from pathlib import Path

import numpy as np
from scipy import special as sp
from scipy.integrate import solve_ivp

from inverse_physics.ellipses import (
    angular_continuation,
    ellipse,
    fit_ellipse,
    radial_pair,
)
from inverse_physics.waves import circle, collocation

K = 4.3
PARAMETERS = np.array([0.25, -0.18, 1.23, 0.76, 0.52])
INC = 0.88
P = np.array([np.cos(INC), np.sin(INC)])


def rim(params, n, scale=1.0, offset=0.0):
    x, y, a, b, psi = params
    axes = np.array([[np.cos(psi), np.sin(psi)], [-np.sin(psi), np.cos(psi)]])
    return [x, y] + circle(n, offset) * [a * scale, b * scale] @ axes


def ray(sign, radii, order):
    """Continue each angular mode from a real direction by its ODE."""
    x, y, a, b, psi = PARAMETERS
    f = np.sqrt(a * a - b * b)
    q = (K * f / 2) ** 2
    u0 = np.arccosh(a / f)
    init = []
    weights = []
    eigen = []
    for ids, basis, first, second, val in [
        (
            np.arange(order + 1),
            sp.mathieu_cem,
            sp.mathieu_modcem1,
            sp.mathieu_modcem2,
            sp.mathieu_a,
        ),
        (
            np.arange(1, order + 1),
            sp.mathieu_sem,
            sp.mathieu_modsem1,
            sp.mathieu_modsem2,
            sp.mathieu_b,
        ),
    ]:
        w = basis(ids, q, np.degrees(INC - psi))[0]
        j, y2, discrepancy = radial_pair(ids, q, u0, basis is sp.mathieu_sem)
        print("Wronskian before repair", sign, order, max(discrepancy), flush=True)
        weights.extend(w * j / (j + 1j * y2))
        v, dv = basis(ids, q, sign * 90.0)
        init.extend(zip(v, -1j * dv))
        eigen.extend(val(ids, q))
    lam = np.array(eigen)

    def rhs(t, vec):
        z = vec.reshape(-1, 2)
        return np.stack((z[:, 1], (lam + 2 * q * np.cosh(2 * t)) * z[:, 0]), axis=1).ravel()

    t = np.log(radii)
    sol = solve_ivp(
        rhs,
        [0.0, t[-1]],
        np.asarray(init, complex).ravel(),
        method="DOP853",
        rtol=3.0e-12,
        atol=2.0e-13,
        t_eval=t,
    )
    if not sol.success:
        raise ValueError(sol.message)
    values = sol.y.reshape(len(lam), 2, -1)
    factor = -2 * np.sqrt(2 / (np.pi * K)) * np.exp(-0.25j * np.pi)
    scaled = factor * (np.array(weights) @ values[:, 0])
    deriv = factor * (np.array(weights) @ values[:, 1])
    center = x + 1j * y
    rot = np.exp(1j * psi)
    z = sign * 1j * radii * rot
    phase = np.exp(1j * K * ((P @ [x, y]) - (z * center.conjugate() + center / z) / 2))
    potential = scaled * phase
    edge = (2j / K * deriv / scaled / z + center.conjugate() - center / z**2).conjugate()
    true = center + sign * f * rot
    return z, potential, edge, true


def run():
    receivers = circle(192)
    rng = np.random.default_rng(290128)
    reports = []
    for params in [
        PARAMETERS,
        np.array([-0.23, 0.51, 1.06, 0.82, -0.27]),
        np.array([0.13, 0.02, 1.16, 0.69, 0.24]),
    ]:
        p0 = params + np.array([0.043, -0.064, 0.12, -0.043, 0.20])
        data, info = collocation(
            K, P, receivers, rim(params, 384), rim(params, 180, 0.82), rim(params, 431, 1.0, 0.24)
        )
        predicted = ellipse(K, params[2], params[3], params[4], params[:2], P, receivers, 20)
        info["relative_disagreement"] = float(
            np.linalg.norm(predicted - data) / np.linalg.norm(data)
        )
        print("forward", params, info, flush=True)
        decisions = []
        mask = np.arange(192) % 16 == 0
        for error in (0.0, 0.0001, 0.01):
            noise = error * np.exp(2j * np.pi * rng.random(mask.sum()))
            fit, training = fit_ellipse(K, P, receivers[mask], data[mask] + noise, p0, order=16)
            future = ellipse(K, fit[2], fit[3], fit[4], fit[:2], P, receivers[~mask], 20)
            val = float(np.linalg.norm(future - data[~mask]) / np.sqrt(sum(~mask)))
            rec = dict(
                error=error,
                fit=fit.tolist(),
                parameter_max=float(max(abs(params - fit))),
                train_rms=training,
                holdout_rms=val,
            )
            decisions.append(rec)
            print("fit", rec, flush=True)
        reports.append(
            dict(truth=params.tolist(), initial=p0.tolist(), solver=info, decisions=decisions)
        )
        if len(reports) == 1:
            pattern = data
    records = []
    radii = np.array([1.0, 1.5, 2.0, 3.0, 4.0, 6.0, 8.0, 12.0, 16.0, 24.0, 32.0, 48.0, 64.0, 80.0])
    for sign in [-1, 1]:
        z, value, edge, true = ray(sign, radii, 24)
        _, converge, _, _ = ray(sign, radii, 20)
        eps = 1.0e-9
        changed = pattern + eps * np.exp(2j * np.pi * rng.random(len(pattern)))
        print("focus", sign, true, edge[-1], flush=True)
        rows = []
        for j, T in enumerate(radii):
            cases = []
            for limit in [8, 12, 16, 20]:
                nominal, gain = angular_continuation(pattern, limit, z[j])
                noisy, _ = angular_continuation(changed, limit, z[j])
                cases.append(
                    dict(
                        degree=limit,
                        absolute_gain=float(gain[0]),
                        error=float(abs(nominal[0] / value[j] - 1)),
                        noisy_error=float(abs(noisy[0] / value[j] - 1)),
                    )
                )
            rows.append(
                dict(
                    T=float(T),
                    magnitude=float(abs(value[j])),
                    rate=float(2 * np.log(abs(value[j])) / K / T),
                    control_order_change=float(abs(converge[j] / value[j] - 1)),
                    focus=[float(edge[j].real), float(edge[j].imag)],
                    focus_error=float(abs(edge[j] - true)),
                    errors=cases,
                )
            )
        records.append(dict(sign=sign, target=[float(true.real), float(true.imag)], readings=rows))
    return dict(
        k=K,
        incidence=INC,
        train_indices=np.flatnonzero(mask).tolist(),
        holdout_count=int(sum(~mask)),
        ellipses=reports,
        receivers=192,
        first_samples=np.stack([pattern.real, pattern.imag], axis=1).tolist(),
        perturbation=eps,
        controls=records,
    )


if __name__ == "__main__":
    data = run()
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(data, indent=2, allow_nan=False) + "\n"
    )
