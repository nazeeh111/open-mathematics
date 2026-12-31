"""Read-only live LIGHTCONE integration test and held-out sparse Maxwell solve."""

import hashlib
import inspect
import json
from pathlib import Path

import numpy as np

from inverse_physics import Experiment, Instrument
from inverse_physics.lightcone import MaxwellPorts


def run():
    from lightcone import box, check_maxwell, lift

    records = {}
    for module in (box, lift, check_maxwell):
        source = Path(inspect.getfile(module)).read_bytes()
        records[module.__name__] = hashlib.sha256(source).hexdigest()
    worlds = {}
    menu, logs = [], []
    for eps in [1.9, 2.8, 3.8]:
        ports = MaxwellPorts.from_box(
            cells=(3, 3, 3),
            padding=(3, 3, 3),
            step=(1.0, 1.0, 1.0),
            pml=1,
            dx=0.003,
            eps=eps,
            ground=False,
            parity=(0, 0, 0),
        )
        worlds[str(eps)] = ports
    actual = "2.8"
    truth = {}
    for i, ghz in enumerate((2.5, 4.0, 6.0)):
        name = f"{ghz}GHz"
        outcomes = {}
        for key, ports in worlds.items():
            a = ports.compile(ghz, retain=True)
            c = ports.compiler
            drive = np.zeros(c.top)
            drive[c.faces[0].span.stop // 2] = 1
            response = ports.observe(a, drive, drive)
            outcomes[key] = response
            jobs = lift.currents(c, drive)
            if len(jobs) != 1 or jobs[0][1] != 1:
                raise ArithmeticError("fixture needs one unfolded edge source")
            field = lift.lift(c, ghz, a["equivalent"] @ drive)
            residual = check_maxwell.check(c.box, ghz, field, jobs)
            sparse = check_maxwell.sparse_reference(c.box, ghz, jobs)
            (comp, x, y, z), _ = jobs[0]
            oracle = sparse[comp][x - int(comp != 0), y - int(comp != 1), z - int(comp != 2)]
            err = abs(complex(*response) - oracle) / abs(oracle)
            if not (err < 3e-7 and residual["relative_rhs"] < 3e-7):
                raise ArithmeticError((response, oracle, err, residual))
            logs.append(
                {
                    "eps": key,
                    "GHz": ghz,
                    "unknowns": c.box.unknowns,
                    "projected": response,
                    "oracle": [float(oracle.real), float(oracle.imag)],
                    "relative_error": float(err),
                    "residual": float(residual["relative_rhs"]),
                    "reciprocity": float(a["reciprocity"]),
                }
            )
            if key == actual:
                truth[name] = [float(oracle.real), float(oracle.imag)]
        menu.append(Experiment.simulate(name, i + 1, outcomes, lambda x: x, 0.0001))
    lab = Instrument({w: w for w in worlds}, menu)
    plan = lab.adaptive()
    name = plan.tests[0]
    survivors = lab.names(lab.observe(name, truth[name]))
    if survivors != (actual,):
        raise ArithmeticError("blind validation failed")
    return {
        "source_sha256": records,
        "logs": logs,
        "plan": plan.encode(),
        "measurement_from_sparse_solver": truth[name],
        "survivors": survivors,
        "scope": "unfolded small dielectric box, port transfer, discrete model only",
    }


if __name__ == "__main__":
    meta = run()
    Path(__file__).with_name("maxwell.json").write_text(json.dumps(meta, indent=2) + "\n")
    print(meta["plan"], meta["survivors"], max(t["relative_error"] for t in meta["logs"]))
