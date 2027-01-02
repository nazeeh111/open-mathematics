"""Package a single offline lab page from the verified solver outputs."""

import json
from fractions import Fraction
from pathlib import Path

import numpy as np

from inverse_physics.band_solver import profile
from inverse_physics.eit import PanelTank
from inverse_physics.waves import ball, circle

BASE = Path(__file__).resolve().parents[1]
DEMO = BASE / "demo"


def read(path):
    return json.loads((BASE / path).read_text())


def bundle():
    sim = read("work/tank_demo.json")
    tank = PanelTank(16, panels=7, modes=1800, contact=0.04)
    _, currents = tank.response(return_flux=True)
    sim["harmonics"] = {}
    for mode, tests in sim["tests"].items():
        z = tank.f @ currents @ np.array(list(tests.values())).T
        z /= np.arange(1, len(z) + 1)[:, None]
        sim["harmonics"][mode] = (
            np.stack((z.real, z.imag), axis=-1).transpose(1, 0, 2).round(8).tolist()
        )
    waves = {}
    for k in [4, 4.12]:
        vals = ball(k, 0.54, [1.0, 0.0], circle(360))[0]
        waves[str(k)] = np.column_stack([vals.real, vals.imag]).round(9).tolist()
    bench = {
        n: read(f"benchmarks/{n}.json")
        for n in (
            "tank",
            "tank_comparison",
            "topology",
            "rates",
            "finite",
            "flow",
            "probe",
            "probe_independent",
            "strip",
        )
    }
    bench["masks"] = read("benchmarks/masks.json")
    bench["twins"] = read("benchmarks/twins.json")
    data = read("benchmarks/feedback.json")
    short = {}
    for sample, label in (("A", "pair"), ("B", "single")):
        for policy in ("feedback", "fixed"):
            steps = data["traces"][label + "-" + policy]["steps"]
            short[sample + "-" + policy] = [
                {k: s[k] for k in ("drive", "phase", "coefficients", "raw_reply")} for s in steps
            ]
    bench["feedback"] = {"plan": data["plan"], "traces": short}
    # Use integer data for all decisions. The radial samples are for display
    # only and describe millionths of a reference radius, times 1000.
    receiver = read("proofs/receiver-plan.json")
    obj = read("proofs/receivers-input.json")
    z = np.asarray(obj["walls"], dtype=float)
    coeff = np.zeros((receiver["candidates"], 1024), complex)
    coeff[:, np.arange(-obj["m"], obj["m"] + 1)] = (z[:, :, 0] + 1j * z[:, :, 1]) / obj[
        "wall_scale"
    ]
    radial = np.sqrt(1 + 2 * (np.fft.ifft(coeff) * 1024).real)
    receiver["walls"] = np.rint(1e9 * (radial - 1)).astype(int).tolist()
    separate = read("benchmarks/receiver_readings.json")
    tick = receiver["unit"] * receiver["scale"]
    for j, t in enumerate(receiver["tests"]):
        t["observed"] = [
            [round(v * tick) - r for v, r in zip(row[j], t["reference"], strict=True)]
            for row in separate["readings"]
        ]
    bench["receivers"] = receiver

    power = read("benchmarks/bands.json")
    bench["bands"] = {
        "materials": [
            dict(order=order, terms=[[j, float(w / 100)] for (j, _), w in profile(x).items()])
            for order, x in zip((2, 4), power["worlds"], strict=True)
        ],
        "weights": [
            list(map(lambda q: float(Fraction(q)), s["weights"]))
            for s in power["adaptive"]["design"]
        ],
        **{
            name: {k: power[name][k] for k in ("readings", "final_replies")}
            for name in ("adaptive", "fixed")
        },
    }
    bench["rod"] = read("benchmarks/thermal.json")
    bench["crossed"] = read("benchmarks/crossed.json")
    bench["fronts"] = read("work/buffered-views.json")
    cases = read("benchmarks/buffered.json")["cases"]
    bench["fronts"]["traces"] = [
        [[v["tests"][i][algo]["overlap"] for algo in ("initial", "revised")] for v in cases]
        for i in (0, 1)
    ]
    bench["preview"] = read("work/preview.json")
    bench["ellipses"] = read("benchmarks/ellipses.json")
    bench["shape"] = {}
    for name, case in read("benchmarks/shape.json").items():
        bench["shape"][name] = dict(
            truth=case["series"][0]["truth"],
            area=case["area"],
            readings=[{"voltages": row["voltages"]} for row in case["series"] + [case["fem"][-1]]],
        )
    page = dict(sim=sim, lab=read("work/tank_visual.json"), waves=waves, **bench)
    return page


def build():
    data = json.dumps(bundle(), allow_nan=False, separators=(",", ":")).replace("<", r"\u003c")
    html = (DEMO / "shell.html").read_text()
    for key, payload in {
        "CSS": (DEMO / "ui.css").read_text(),
        "DATA": "const DATA=" + data + ";",
        "DECISION": (DEMO / "decision.js").read_text(),
        "APP": (DEMO / "wall.js").read_text() + "\n" + (DEMO / "lab.js").read_text(),
    }.items():
        assert html.count("/*" + key + "*/") == 1
        html = html.replace("/*" + key + "*/", payload)
    (DEMO / "index.html").write_text(html)
    print("Offline lab,", len(html), "characters")


if __name__ == "__main__":
    build()
