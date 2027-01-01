"""Fixed-settings pressure paths with separate point source synthesis and scoring."""

import hashlib
import json
from pathlib import Path

import numpy as np
from scipy import ndimage

from inverse_physics.paths import pressure_map, trace_and_fill
from inverse_physics.waves import circle, collocation

BASE = Path(__file__).parent
PROTOCOL = BASE / "path_protocol.json"
SHA = "15cadf84a68dac98f5926f58193d040d52652ca927b4c3a322dd6b57cd9dd3b9"


def geometry(name, phi, protocol):
    size, extent = protocol["size"], protocol["extent"]

    def radii(t):
        if name == "flower":
            return (
                1
                + 0.065 * np.cos(3 * t - 0.9)
                + 0.031 * np.sin(2 * t)
                + 0.011 * np.cos(4 * t + 0.3)
            )
        if name == "ellipse":
            return 1 / np.sqrt((np.cos(t - 0.84) / 1.21) ** 2 + (np.sin(t - 0.84) / 0.83) ** 2)
        if name == "pear":
            return 1 + 0.12 * np.cos(2 * t - 0.1) + 0.053 * np.cos(3 * t + 0.55)
        if name == "disk":
            return np.ones_like(t)
        values = protocol["closed_radius"]
        return values[0] + sum(
            a * np.cos(l * t + b) for l, (a, b) in enumerate(zip(values[1:], phi, strict=True), 2)
        )

    def rim(count, offset, scale):
        nodes = circle(count, offset)
        if name == "pair":
            return np.concatenate([[s * 0.72, 0] + 0.43 * scale * nodes for s in (-1, 1)])
        return scale * nodes * radii(np.arctan2(nodes[:, 1], nodes[:, 0]))[:, None]

    x = np.linspace(-extent, extent, size)
    xx, yy = np.meshgrid(x, -x)
    if name == "pair":
        truth = (abs(xx) - 0.72) ** 2 + yy**2 <= 0.43**2
    else:
        truth = np.hypot(xx, yy) <= radii(np.arctan2(yy, xx))
    return rim, truth


def score(truth, reached, estimate):
    return dict(
        overlap=float(np.count_nonzero(estimate & truth) / np.count_nonzero(estimate | truth)),
        leaked_fraction=float(np.mean(reached[truth])),
        excluded_fraction=float(np.mean(~estimate[truth])),
        area_ratio=float(np.mean(estimate) / np.mean(truth)),
        components=int(ndimage.label(estimate)[1]),
    )


def one(name, phi, config, plots):
    rim, truth = geometry(name, phi, config)
    k, angle = config["k"], config["angle"]
    n = config["receivers"]
    f, info = collocation(
        k,
        [np.cos(angle), np.sin(angle)],
        circle(n),
        rim(296, 0.31, 1),
        rim(132, 0.71, 0.74),
        rim(467, 0.11, 1),
    )
    noise = np.exp(2j * np.pi * np.random.default_rng(config["error_seed"]).random(n))
    runs = []
    for eps in config["errors"]:
        quality = pressure_map(
            k,
            angle,
            f + eps * noise,
            **{t: config[t] for t in ("size", "extent", "cutoff", "order", "steps", "seed")},
        )
        for h in config["thresholds"]:
            reach, estimate = trace_and_fill(
                quality, h, extent=config["extent"], rolling=config["rolling"]
            )
            runs.append(dict(error=eps, threshold=h, **score(truth, reach, estimate)))
            if name in ("flower", "pair", "held-01"):
                plots[name, eps, h] = dict(
                    truth=truth, quality=quality, reach=reach, estimate=estimate
                )
    print(
        name,
        "wall",
        format(info["boundary_max"], ".2g"),
        "overlap",
        *(round(s["overlap"], 3) for s in runs),
        flush=True,
    )
    return dict(
        name=name,
        diagnostics=info,
        phases=list(map(float, phi)),
        runs=runs,
        clean_samples=np.column_stack([f.real, f.imag]).tolist(),
    )


def run():
    if hashlib.sha256(PROTOCOL.read_bytes()).hexdigest() != SHA:
        raise RuntimeError("The archived settings changed. Record a new experiment.")
    cfg = json.loads(PROTOCOL.read_text())
    plots = {}
    pilot = [one(name, [], cfg, plots) for name in ["disk", "flower", "ellipse", "pear", "pair"]]
    rng = np.random.default_rng(cfg["test_seed"])
    cases = [
        one(f"held-{i + 1:02d}", rng.uniform(0, 2 * np.pi, 4), cfg, plots)
        for i in range(cfg["test_count"])
    ]
    summary = []
    for eps in cfg["errors"]:
        group = [
            t
            for row in cases
            for t in row["runs"]
            if t["error"] == eps and t["threshold"] == cfg["primary"]
        ]
        summary.append(
            dict(
                error=eps,
                mean_overlap=float(np.mean([t["overlap"] for t in group])),
                median_overlap=float(np.median([t["overlap"] for t in group])),
                worst_overlap=min(t["overlap"] for t in group),
                leaks_above_10_percent=sum(t["leaked_fraction"] > 0.1 for t in group),
            )
        )
    # Working figure input. The numbers and the clean samples are in the public record.
    target = BASE.parent / "work"
    target.mkdir(exist_ok=True)
    np.savez_compressed(
        target / "fronts.npz",
        **{
            f"{name}_{eps}_{h}_{key}": v
            for (name, eps, h), data in plots.items()
            for key, v in data.items()
        },
    )
    return dict(
        protocol_sha256=SHA,
        pilot=pilot,
        held=cases,
        summary=summary,
        scope="Numerical diagnostic. No data-dependent tuning on the held cases. The finite asymptotic algorithm has a different schedule.",
    )


if __name__ == "__main__":
    data = run()
    print(data["summary"], flush=True)
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(data, indent=2, allow_nan=False) + "\n"
    )
