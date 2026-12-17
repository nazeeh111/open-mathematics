#!/usr/bin/env python3
"""Check the published data and a deliberately false total against Lean.

Run after ./check.sh. The only generated source is a downstream client.
No entries in the JSON file are used to construct the mathematical proof.
"""
import json
import os
from pathlib import Path
import subprocess
import sys


root = Path(__file__).resolve().parent
os.chdir(root)
data = json.loads((root.parent / "filtrations.json").read_text())
if set(data) != {"K_6,6", "K_5,7"}:
    raise ValueError("unexpected filtration names")

runs = [path.parent for path in Path(".lake").glob("replay.*/Acceptance.olean")]
if len(sys.argv) > 1:
    build = Path(sys.argv[1]).resolve()
else:
    if not runs:
        raise FileNotFoundError("run ./check.sh first")
    build = max(runs, key=lambda d: (d / "Acceptance.olean").stat().st_mtime).resolve()

def checked_nat(x):
    if type(x) is not int or x < 0:
        raise ValueError("expected natural number data")
    return str(x)


def run(name, contents):
    src = build / (name + ".lean")
    src.write_text(contents, encoding="utf-8")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env["LEAN_PATH"] = str(build) + os.pathsep + env.get("LEAN_PATH", "")
    return subprocess.run(["lean", "-j1", "-DwarningAsError=true", src], env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)


preamble = """import Acceptance
open FlagPersistence
set_option maxRecDepth 50000
set_option maxHeartbeats 0
"""
claims = [preamble]
for key, order, pivot in [("K_6,6", "sectionSeven", 36), ("K_5,7", "competitor", 35)]:
    row = data[key]
    if len(row["edges"]) != 66 or len(row["betti_1"]) != 66:
        raise ValueError("incorrect trace length")
    pairs = ", ".join(f"({checked_nat(x)}, {checked_nat(y)})" for x, y in row["edges"])
    vals = ", ".join(map(checked_nat, row["betti_1"]))
    claims.append(f"""
example : {order}.map (fun e => (e.1.val + 1, e.2.val + 1)) =
    [{pairs}] := by decide +kernel

example (K : Type*) [Field K] :
    traceFrom K 0 {order} = [{vals}] := by
  rw [{order}_trace]
  decide +kernel

example : ({order}Trace.take {pivot}).sum = {checked_nat(row['before'])} ∧
    ({order}Trace.drop {pivot}).sum = {checked_nat(row['after'])} ∧
    {order}Trace.sum = {checked_nat(row['total'])} := by decide +kernel
""")
match = run("PublishedData", "".join(claims))
if match.returncode:
    raise RuntimeError(match.stdout)
print("Both edge lists, 132 Betti numbers and all six sums agree with Lean.", flush=True)

wrong = run("WrongScore", preamble + """
example (K : Type*) [Field K] : total K competitor = 519 :=
  competitor_total K
""")
if (wrong.returncode == 0 or "type mismatch" not in wrong.stdout.lower()
        or "519" not in wrong.stdout or "520" not in wrong.stdout):
    raise RuntimeError("unexpected result of the false-score control\n" + wrong.stdout)
print("Lean rejected the false competitor score 519.")
