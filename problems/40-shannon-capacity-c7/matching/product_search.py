"""Refit common-bit schedules on the three proposed product graphs.

Use only the graph portion of each new plan. Start all prices and
probabilities at the preceding step, ultimately the phased certificate.
A checkpoint binds the accepted input plan, graph, software and step.
This heuristic has no role in the verification of either conclusion.
"""

import argparse
import json
from copy import deepcopy
from hashlib import sha256
from pathlib import Path

import numpy as np
import phase_search as phase
import pool_search as pools
import scipy
from scipy.linalg import solve

ROOT = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("assertions required")


def read(f):
    return json.loads(f.read_bytes())


def model(p):
    v = phase.initialise(p)
    assert len(p["phases"]) == 2
    rows = []
    for weight, records in p["phases"]:
        assert weight == 1
        y = phase.Y.copy()
        for ids, nums in zip(phase.G, records, strict=True):
            assert len(ids) == len(nums) and sum(nums) == pools.F
            y[ids] = [k / pools.F for k in nums]
        rows.append(y)
    return v, np.array(rows), np.array([0.5, 0.5])


def refit(plan, first):
    v, W, omega = model(plan)
    now = phase.balance(v, W, omega)
    for i in range(17):
        print("round", i, "score", now[1], flush=True)
        step = phase.improve(now, W, omega, first + i)
        if step is None and first + i < 18:
            step = phase.improve(now, W, omega, 19)
        if step is None:
            break
        now, W = step
    return phase.fit(plan, now, W, omega)


def polish(plan):
    # The nonlinear solver may leave a relative error of the same
    # order as the required excess. At the final integer threshold
    # and rounded probabilities take another common price step.
    v, W, omega = model(plan)
    for _ in range(5):
        score, g, H = phase.get(v, W, omega)
        n = phase.N
        dv = solve(H[:n, :n], -g[:n], assume_a="sym")
        print("polish", score, "step", max(abs(dv)), flush=True)
        if max(abs(dv)) < 6.0e-15:
            break
        v = v + dv
    x, u = phase.K.prices(v)
    plan.update(
        x=[round(z * 10**17) * 10**13 for z in x],
        u=[round(z * 10**17) * 10**13 for z in u],
    )
    return plan


def graphs():
    a = read(ROOT / "augmented-plan.json")["refinement"]
    yield "augmented", a, 4
    x = deepcopy(a)
    for i, old, new in [(171, [17, 3], [167, 7]), (191, [17, 18], [167, 85])]:
        assert x["nodes"][i][1] == old
        x["nodes"][i][1] = new
    yield "two-products", x, 15
    y = read(ROOT / "recombined-plan.json")["refinement"]
    assert x["nodes"] == y["nodes"][:202]
    yield "unions", y, 19
    yield "recombined", y, None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument(
        "--through",
        choices=["augmented", "two-products", "unions", "recombined"],
        default="recombined",
    )
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    plan = read(ROOT / "phased-plan.json")
    sources = {
        name: sha256((ROOT / (name + ".py")).read_bytes()).hexdigest()
        for name in (
            "product_search",
            "phase_search",
            "pool_search",
            "role_prices",
            "optimize",
            "search",
            "leafdag",
        )
    }
    for tag, graph, start in graphs():
        dest = args.directory / (tag + ".json")
        stamp = args.directory / (tag + ".receipt")
        plan["refinement"] = graph
        inputs = phase.fingerprint(
            [plan, sources, tag, start, np.__version__, scipy.__version__]
        )
        if stamp.exists():
            meta = read(stamp)
            if (
                meta["input"] != inputs
                or sha256(dest.read_bytes()).hexdigest() != meta["output"]
            ):
                raise ValueError(f"checkpoint mismatch for {tag}")
            print("verified and reused", tag, meta["output"], flush=True)
            plan = read(dest)
        else:
            print("fitting", tag, flush=True)
            plan = polish(plan) if start is None else refit(plan, start)
            pools.write_new(dest, plan)
            digest = sha256(dest.read_bytes()).hexdigest()
            pools.write_new(stamp, {"input": inputs, "output": digest})
            print("saved candidate", tag, plan["numerator"], digest, flush=True)
        if tag == args.through:
            break


if __name__ == "__main__":
    main()
