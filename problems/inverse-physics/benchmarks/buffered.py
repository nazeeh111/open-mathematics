"""Independent forward solver and new shapes, with both path rules scored."""

import hashlib
import json
from pathlib import Path

import numpy as np

from inverse_physics.layers import far_field, radial_wall
from inverse_physics.paths import buffered_estimate, pressure_map, trace_and_fill

from .paths import score

BASE = Path(__file__).parent
PROTOCOL = BASE / "buffered_protocol.json"
SHA = "a877298c33bb173856b0d7c4eaca38e0683fd732717a4f59499cc99d2213b8dd"


def synthesis(settings, center, phases):
    def walls(n):
        if phases is None:
            return [radial_wall(n, 0.43, center=offset) for offset in (-0.72, 0.72)]
        return [radial_wall(n, settings["radius_center"], phases, settings["harmonics"], center)]

    angles = 2 * np.pi * np.arange(settings["receivers"]) / settings["receivers"]
    coarse, rc = far_field(settings["k"], settings["angle"], angles, walls(144))
    fine, rf = far_field(settings["k"], settings["angle"], angles, walls(288))
    return fine, dict(solve_residual=max(rc, rf), refinement=float(np.max(abs(coarse - fine))))


def truth_for(settings, center, phases):
    window = settings["settings"]
    g = np.linspace(-window["extent"], window["extent"], window["size"])
    x, y = np.meshgrid(g, -g)
    if phases is None:
        return (abs(x) - 0.72) ** 2 + y**2 <= 0.43**2
    z = x + 1j * y - center
    r = settings["radius_center"] + sum(
        a * np.cos(j * np.angle(z) + b)
        for j, (a, b) in enumerate(zip(settings["harmonics"], phases, strict=True), 2)
    )
    return abs(z) <= r


def rle(mask):
    flat = np.r_[0, mask.astype(int).ravel(), 0]
    return np.flatnonzero(np.diff(flat)).tolist()


def experiment(settings, center, phases, label, errors, views):
    k, phi = settings["k"], settings["angle"]
    readings, stats = synthesis(settings, center, phases)
    tests = []
    frames = []
    for rule in settings["rule"]:
        eps = rule["error"]
        noise = np.exp(2j * np.pi * errors.random(len(readings))) * eps
        y = readings + noise
        old = pressure_map(k, phi, y, cutoff=18, **settings["settings"])
        reach0, est0 = trace_and_fill(
            old, 0.022, extent=settings["settings"]["extent"], rolling=settings["rolling"]
        )
        reach, est, _ = buffered_estimate(
            k,
            phi,
            y,
            cutoff=rule["cutoff"],
            threshold=rule["threshold"],
            rolling=settings["rolling"],
            **settings["settings"],
        )
        truth = truth_for(settings, center, phases)
        tests.append(
            dict(error=eps, initial=score(truth, reach0, est0), revised=score(truth, reach, est))
        )
        if label in ("01", "02", "03", "pair"):
            frames.append(
                dict(
                    truth=rle(truth),
                    initial=dict(reached=rle(reach0), estimate=rle(est0)),
                    revised=dict(reached=rle(reach), estimate=rle(est)),
                )
            )
    if frames:
        views[label] = dict(frames=frames, score=tests)
    print(
        label,
        "consistency %.2g" % stats["refinement"],
        *(f"{v['initial']['overlap']:.3f} -> {v['revised']['overlap']:.3f}" for v in tests),
        flush=True,
    )
    return dict(
        label=label,
        center=[float(center.real), float(center.imag)],
        phases=list(map(float, phases)) if phases is not None else None,
        diagnostics=stats,
        tests=tests,
        clean_readings=np.column_stack([readings.real, readings.imag]).tolist(),
    )


def run():
    if hashlib.sha256(PROTOCOL.read_bytes()).hexdigest() != SHA:
        raise ValueError("changed fixed protocol")
    p = json.loads(PROTOCOL.read_text())
    rng = np.random.default_rng(p["seeds"]["shapes"])
    errors = np.random.default_rng(p["seeds"]["errors"])
    views = {}
    cases = []
    for j in range(p["count"]):
        center = complex(*rng.uniform(-p["offset_limit"], p["offset_limit"], 2))
        phases = rng.uniform(0, 2 * np.pi, len(p["harmonics"]))
        cases.append(experiment(p, center, phases, f"{j + 1:02d}", errors, views))
    pair = experiment(p, 0j, None, "pair", errors, views)
    summary = []
    for index, settings in enumerate(p["rule"]):
        for method in ("initial", "revised"):
            scores = [row["tests"][index][method] for row in cases]
            values = [item["overlap"] for item in scores]
            summary.append(
                dict(
                    error=settings["error"],
                    method=method,
                    mean=float(np.mean(values)),
                    median=float(np.median(values)),
                    worst=float(np.min(values)),
                    leaking=sum(item["leaked_fraction"] > 0.1 for item in scores),
                    below_90=sum(value < 0.9 for value in values),
                )
            )
    target = BASE.parent / "work"
    target.mkdir(exist_ok=True)
    (target / "buffered-views.json").write_text(
        json.dumps(
            {"cases": views, "size": p["settings"]["size"], "summary": summary},
            separators=(",", ":"),
        )
        + "\n"
    )
    return dict(protocol_sha256=SHA, cases=cases, negative=pair, summary=summary)


if __name__ == "__main__":
    data = run()
    print(data["summary"])
    tmp = Path(__file__).with_suffix(".json")
    tmp.write_text(json.dumps(data, indent=2, allow_nan=False) + "\n")
