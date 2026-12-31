"""Compare exact fixed/adaptive designs with blind tank replay, using no truth to plan."""

import json
from pathlib import Path

from inverse_physics import Instrument

from .cross_solver import make_lab

ROOT = Path(__file__).resolve().parents[1]


def run():
    data = json.loads((ROOT / "work" / "tank_demo.json").read_text())
    summary = {}
    for label in ("full", "restricted"):
        plots = {w["id"]: w[label] for w in data["worlds"]}
        names = list(data["tests"][label])
        lab = make_lab(plots, names, data["allowance"], data["noise"])
        stored = lab.encode()
        lab = Instrument.from_dict(stored)
        a, b = lab.adaptive(), lab.fixed()
        cases = []
        for w, values in data["measured"].items():
            state = lab.full
            trace = []
            while not lab.accepted(state):
                next_test = lab.adaptive(state).tests[0]
                trace.append(next_test)
                try:
                    state = lab.observe(next_test, values[label][names.index(next_test)], state)
                except ValueError:
                    if w != "outside":
                        raise
                    state = 0
                    break
            if w != "outside":
                assert w in lab.names(state)
                assert len(trace) <= a.cost and lab.accepted(state) == list(lab.reports[w])
            else:
                assert state == 0
            cases.append(
                {"case": w, "trace": trace, "survivors": lab.names(state) if state else []}
            )
        assert a.cost <= b.cost and lab.obstruction_witness() is None
        print(label, a, b, len(lab.obstructions()), flush=True)
        summary[label] = {
            "adaptive": a.encode(),
            "fixed": b.encode(),
            "obstructions": len(lab.obstructions()),
            "exact_policy_replays": cases,
        }
        if label == "full":
            (ROOT / "examples" / "tank.json").write_text(json.dumps(stored, indent=2) + "\n")
    return summary


if __name__ == "__main__":
    Path(__file__).with_suffix(".json").write_text(json.dumps(run(), indent=2) + "\n")
