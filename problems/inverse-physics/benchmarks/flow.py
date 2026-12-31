"""Independent angular-continuation experiment, and transport failure audit."""

import hashlib
import json
from pathlib import Path

import numpy as np

from inverse_physics import flow, waves

HERE = Path(__file__).parent
PROTOCOL = HERE / "wave_protocol.json"
SHA = "356fe640ca390405abdbe794b76679116cbb49f156bab135ca2dd29e61ba92b6"


def radius(body, angles):
    return 1 + sum(a * np.cos(l * angles + phase) for l, a, phase in body["harmonics"])


def data(body, spec):
    k, angle = body["k"], body["direction"]
    p = [np.cos(angle), np.sin(angle)]
    th = waves.circle(spec["receiver_count"])

    def geom(m, a):
        u = waves.circle(m, a)
        return u * radius(body, np.arctan2(u[:, 1], u[:, 0]))[:, None]

    def generate(freq, refine=False):
        if refine:
            b, y = geom(344, 0.817), 0.7 * geom(114, 0.563)
        else:
            b, y = geom(spec["wall_count"], 0.2), spec["scale"] * geom(spec["source_count"], 0.1)
        return waves.collocation(freq, p, th, b, y, geom(spec["residual_count"], 0.53))

    h = spec["frequency_step"]
    f, info = generate(k)
    f2, check = generate(k, True)
    info["refined_residual"] = check["boundary_max"]
    info["difference"] = float(np.linalg.norm(f - f2) / np.linalg.norm(f2))
    df = sum(w * generate(k + j * h)[0] for w, j in [(1, -2), (-8, -1), (8, 1), (-1, 2)]) / (12 * h)
    return f, df, info


def stress(body, protocol, rng):
    k, angle = body["k"], body["direction"]
    f, df, info = data(body, protocol["synthesis"])
    g = protocol["grid"]
    r = np.linspace(g["inner"], g["outer"], g["radial_count"])
    t = np.arange(g["angular_count"]) * 2 * np.pi / g["angular_count"]
    truth = radius(body, t)
    actual_area = float(np.pi * np.mean(truth**2))
    studies = []
    for error in protocol["relative_errors"]:
        observed = f + error * max(abs(f)) * np.exp(2j * np.pi * rng.random(len(f)))
        for m in protocol["orders"]:
            estimate, residual, edge = flow.radial_scan(k, angle, observed, m, r, t)
            delta = abs(estimate - truth)
            studies.append(
                dict(
                    noise=error,
                    order=m,
                    mean=float(delta.mean()),
                    worst=float(delta.max()),
                    clipped=int(edge.sum()),
                    norm=float(residual.max()),
                    area=float(np.pi * np.mean(estimate**2)),
                    estimate=estimate.round(7).tolist(),
                    amplified_bound=flow.coefficient_error(k, m, g["inner"], error * max(abs(f))),
                )
            )
    order = protocol["selected_order"]
    joint = flow.radial_scan(k, angle, f, order, r, t, slope=df)[0]
    current = flow.Current(k, angle, f, df, order, g["inner"], g["outer"])
    spec = protocol["trajectory"]
    cuts = np.linspace(0, spec["s_final"], spec["time_steps"] + 1)[1:]
    points, rows = current.trace(spec["launch"], cuts, step=spec["step"])
    rad, theta = points.transpose(1, 0, 2)
    path_excess = radius(body, theta) - rad
    for i, a in enumerate(rows):
        a["inside"] = float(max(0.0, path_excess[: i + 2].max()))
        a["unrecovered_fraction"] = 1.0 - a["production"] / a["flux"]
        a["area_error"] = a["remaining_disk"] - actual_area
    return dict(
        k=k,
        angle=angle,
        diagnostics=info,
        area=actual_area,
        truth=truth.round(7).tolist(),
        measurements=np.column_stack((f.real, f.imag, df.real, df.imag)).tolist(),
        experiments=studies,
        paths=points[:, :, ::2].round(6).tolist(),
        flux=rows,
        joint_max_error=float(np.max(abs(joint - truth))),
    )


def corrugations():
    k = 2.25
    out = []
    for m in (3, 5, 7, 9, 11, 13, 15, 17, 19):
        amplitude = 0.02 * np.exp(-0.15 * m)

        def geom(n, offset, sign, m=m, amplitude=amplitude):
            a = waves.circle(n, offset)
            return a * (1 + amplitude * sign * np.cos(m * np.arctan2(a[:, 1], a[:, 0])))[:, None]

        gaps, defects = [], []
        for nsource in (80, 132):
            obs = []
            for sign in (1, -1):
                y, diag = waves.collocation(
                    k,
                    [1.0, 0.0],
                    waves.circle(240),
                    geom(3 * nsource, 0.159, sign),
                    0.73 * waves.circle(nsource, 0.022),
                    geom(673, 0.523, sign),
                )
                obs.append(y)
                defects.append(diag["boundary_max"])
            gaps.append(float(max(abs(obs[1] - obs[0]))))
        out.append(dict(m=m, amplitude=float(amplitude), far_gaps=gaps, wall_defects=defects))
    return out


def run():
    assert hashlib.sha256(PROTOCOL.read_bytes()).hexdigest() == SHA
    pro = json.loads(PROTOCOL.read_text())
    rng = np.random.default_rng(pro["seed"])
    report = dict(protocol=SHA, selected_order=pro["selected_order"], grid=pro["grid"])
    for name in ("calibration", "withheld"):
        a = stress(pro[name], pro, rng)
        print(name, a["diagnostics"], a["flux"][-1], flush=True)
        for row in a["experiments"]:
            print(
                row["noise"],
                row["order"],
                "%.3g" % row["mean"],
                "%.3g" % row["worst"],
                row["clipped"],
                flush=True,
            )
        report[name] = a
    report["corrugations"] = corrugations()
    for item in report["corrugations"]:
        print(item["m"], item["far_gaps"], max(item["wall_defects"][-2:]))
    return report


if __name__ == "__main__":
    HERE.joinpath("flow.json").write_text(
        json.dumps(run(), allow_nan=False, separators=(",", ":")) + "\n"
    )
