"""Probe the nonlinear crossover, controls for displacement and wrong contrast."""

import json
from pathlib import Path

import numpy as np
from scipy.optimize import minimize_scalar

from inverse_physics.eit import Disk, modal_loss, pair


def matched(a, p, h, angle=0.0, n=5, order=14):
    q = 2 * p / (1 - p)
    r2 = modal_loss(pair(a, h, angle, q), n=n, order=order, padding=20)
    r1 = modal_loss([Disk(0j, np.sqrt(2) * a, q)], n=n, order=order, padding=20)
    return np.linalg.norm(r2 - r1, 2)


def run():
    rates, checks = [], []
    for p in (0.12, 0.5, 0.92):
        for a in (0.003, 0.0008, 0.0002, 0.00005):
            hp = (np.sqrt(3) * p / 8) ** 0.25 * np.sqrt(a)
            pred = np.sqrt(6 * np.sqrt(3)) * p**1.5 * a**3
            opt = minimize_scalar(
                lambda x, a=a, p=p, hp=hp, pred=pred: matched(a, p, x * hp) / pred,
                bounds=(0.68, 1.42),
                method="bounded",
                options={"xatol": 1e-6},
            )
            if not opt.success:
                raise ArithmeticError("crossover optimization failed")
            observed = matched(a, p, hp, 0.325, 8, 24)
            rates.append(
                dict(
                    a=a,
                    p=p,
                    asymptotic_half_separation=hp,
                    local_minimum_h_over_prediction=opt.x,
                    local_minimum_gap_over_prediction=opt.fun,
                    rotated_gap_at_prediction_over_limit=observed / pred,
                    limit=pred,
                )
            )
    # Deliberately hard off-center single rivals, perturbed at the asymptotic scale.
    # These are a stress test on a finite set, not a proof of a global infimum.
    rng = np.random.default_rng(312309)
    for i in range(48):
        p = rng.uniform(0.1, 0.85)
        a = rng.uniform(0.0005, 0.005)
        h = (np.sqrt(3) * p / 8) ** 0.25 * np.sqrt(a) * rng.uniform(0.8, 1.2)
        if h > 1 / 16:
            continue
        q = 2 * p / (1 - p)
        target = modal_loss(pair(a, h, rng.uniform(0, np.pi), q), n=6)
        single = modal_loss([Disk(0j, np.sqrt(2) * a, q)], n=6)
        cost = np.linalg.norm(target - single, 2)
        values = []
        for _ in range(8):
            r = rng.uniform(1.32, 1.5) * a
            pp = min(0.999, 2 * p * (a / r) ** 2 * (1 + rng.uniform(-a, a)))
            c = rng.uniform(0.001, 1) * a * np.exp(2j * np.pi * rng.random())
            other = modal_loss([Disk(c, r, 2 * pp / (1 - pp))], n=6)
            values.append(np.linalg.norm(target - other, 2) / cost)
        checks.extend(values)
    curve = []
    a, p = 0.0016, 0.5
    for h in np.geomspace(a * 1.08, 1 / 16, 53):
        g, d = 4 * p * a * a * h * h, p * p * a**4 / h**2
        curve.append([h, matched(a, p, h, order=24), (np.hypot(d, 2 * g) + d) / 2])
    return {
        "rates": rates,
        "rival_samples": len(checks),
        "seed": 312309,
        "minimum_sampled_gap_over_centered": min(checks),
        "max_error_at_smallest_a": max(
            abs(r["rotated_gap_at_prediction_over_limit"] - 1) for r in rates if r["a"] == 0.00005
        ),
        "curve_columns": ["half_separation", "truncated_norm", "crossover_asymptote"],
        "curve_a": a,
        "curve_p": p,
        "curve": curve,
    }


if __name__ == "__main__":
    result = run()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2) + "\n")
    print(
        result["max_error_at_smallest_a"],
        result["minimum_sampled_gap_over_centered"],
        result["rival_samples"],
        result["rates"][-1],
    )
