"""Blind Laurent-map fits with a separate layer-potential data generator.

Run python -B -m benchmarks.maps --write. The settings are frozen by digest.
One complex receiver is chosen before its observation is disclosed.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

import numpy as np

from inverse_physics.layers import far_field
from inverse_physics.maps import budget, fit, propose, source_model, wall

BASE = Path(__file__).resolve().parent
PROTOCOL = BASE / "map_protocol.json"
DIGEST = "01b93569f99221d2c3d9b188202b87c4f4e94048276c093c2636999702947566"


def shape(s, i, rng):
    degree = (
        s["true_degree_cycle"][i % len(s["true_degree_cycle"])]
        if i < s["n"]
        else s["control_degrees"][i - s["n"]]
    )
    center = rng.uniform(*s["shifts"], 2)
    a = rng.uniform(*s["scale"])
    radius = rng.uniform(*s["weighted_coefficient_range"])
    strength = rng.uniform(0.4, 1.6, degree)
    phase = rng.uniform(0, 2 * np.pi, degree)
    b = a * radius * strength / strength.sum() / np.arange(1, degree + 1) * np.exp(1j * phase)
    parameters = np.r_[center, a, np.column_stack((b.real, b.imag)).ravel()]
    assert abs(budget(parameters) - radius) < 1e-14
    return parameters


def acquire(s, parameters, theta):
    def generate(n):
        # Independent periodic logarithmic quadrature, no point sources.
        powers = np.r_[1.0, 0.0, -np.arange(1.0, (len(parameters) - 3) // 2 + 1)]
        c = np.r_[parameters[2], complex(*parameters[:2]), parameters[3::2] + 1j * parameters[4::2]]
        w = []
        for r in range(3):
            coeff = np.zeros(n, complex)
            coeff[powers.astype(int)] = n * (1j * powers) ** r * c
            w.append(np.fft.ifft(coeff))
        return far_field(s["k"], s["incident"], theta, [w])

    (coarse, r0), (fine, r1) = [generate(n) for n in s["cfie_grids"]]
    return fine, dict(refinement=float(np.max(abs(coarse - fine))), linear_residual=max(r0, r1))


def estimate(s, angles, y, chosen):
    # Only the selected rows are received by the numerical inverse.
    return fit(
        s["k"],
        s["incident"],
        angles[chosen],
        y[chosen],
        degree=s["degree_fitted"],
        start=s["initial_radius"],
        noise=s["noise_modulus"],
        order=s["mfs_order"],
        steps=s["max_iterations"],
        max_budget=s["budget"],
    )


def score(s, fit_result, truth, test_angles, reference):
    est, history = fit_result
    predicted, _, boundary = source_model(
        s["k"], s["incident"], test_angles, est, order=s["mfs_order"], sensitivity=False
    )
    size = max(len(est), len(truth))

    def pad(v):
        return np.pad(v, (0, size - len(v)))

    return dict(
        coefficient_error=float(np.linalg.norm(pad(est) - pad(truth))),
        wall_error=float(np.max(abs(wall(est, 2048)[0] - wall(truth, 2048)[0]))),
        unseen_relative=float(np.linalg.norm(predicted - reference) / np.linalg.norm(reference)),
        residual=history[-1]["residual"],
        budget=history[-1]["budget"],
        boundary=boundary,
        iterations=len(history) - 1,
        estimate=est.tolist(),
        history=history,
    )


def outcome(s, i, seed):
    rng = np.random.default_rng(seed)
    truth = shape(s, i, rng)
    all_angles = np.arange(s["full_grid"]) * 2 * np.pi / s["full_grid"]
    known = np.arange(s["full_grid"]) % s["available_stride"] == 0
    angles = all_angles[known]
    exact, diagnostics = acquire(s, truth, all_angles)
    raw = exact[known] + s["noise_modulus"] * np.exp(2j * np.pi * rng.random(len(angles)))
    first = estimate(s, angles, raw, s["initial"])
    design = propose(
        s["k"],
        s["incident"],
        angles,
        first[0],
        s["initial"],
        order=s["mfs_order"],
        damping=s["damping"],
    )
    action = design["index"]
    adaptive = estimate(s, angles, raw, s["initial"] + [action])
    fixed = (
        adaptive if action == s["fixed"] else estimate(s, angles, raw, s["initial"] + [s["fixed"]])
    )

    def evaluate(result):
        return score(s, result, truth, all_angles[~known], exact[~known])

    def pairs(f):
        return np.column_stack((f.real, f.imag)).round(13).tolist()

    return dict(
        case=i + 1,
        degree=int((len(truth) - 3) / 2),
        control=(i >= s["n"]),
        truth=truth.tolist(),
        diagnostics=diagnostics,
        decision=dict(
            next=action,
            prior_trace=design["before"],
            scores=design["scores"],
            forecasts=pairs(design["predicted"]),
            observations=pairs(raw),
        ),
        start=evaluate(first),
        fixed=evaluate(fixed),
        adaptive=evaluate(adaptive),
    )


def summary(rows):
    out = {}
    for key in ("start", "fixed", "adaptive"):
        out[key] = {
            name: float(np.median([row[key][name] for row in rows]))
            for name in ("coefficient_error", "wall_error", "unseen_relative", "boundary")
        }
    out["better_than_fixed"] = sum(
        row["adaptive"]["wall_error"] < row["fixed"]["wall_error"] for row in rows
    )
    out["ties"] = sum(row["decision"]["next"] == 26 for row in rows)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    assert hashlib.sha256(PROTOCOL.read_bytes()).hexdigest() == DIGEST
    s = json.loads(PROTOCOL.read_text())
    seeds = np.random.SeedSequence(s["seed"]).spawn(s["n"] + s["out_of_class"])
    cases = []
    for i, seed in enumerate(seeds):
        row = outcome(s, i, seed)
        cases.append(row)
        print(
            i + 1,
            row["degree"],
            row["decision"]["next"],
            *(round(row[name]["wall_error"], 6) for name in ("start", "fixed", "adaptive")),
            flush=True,
        )
    results = dict(
        settings=s,
        protocol_sha256=DIGEST,
        cases=cases,
        nominal=summary(cases[: s["n"]]),
        controls=summary(cases[s["n"] :]),
    )
    print("Nominal", results["nominal"])
    print("Control", results["controls"])
    if args.write:
        (BASE / "maps.json").write_text(json.dumps(results, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
