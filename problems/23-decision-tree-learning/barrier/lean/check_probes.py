"""Independent Lean statements, their negative controls, and kernel replay.

Run after the module build documented in edge-probes/verification.md.
Use "lake env python3 -BO check_probes.py" from this directory.
Each mutation is checked on a separate copy in its own namespace.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
from tempfile import NamedTemporaryFile

BASE = Path(__file__).resolve().parent
OUT = BASE / ".lake/build/lib/lean"
LEAN = ["lean", "-DwarningAsError=true"]

CASES = {
    "ProbeAcceptance": [
        ("signed depth", "1+(q+1)*(d-1)", "1+q*(d-1)"),
        ("edge threshold", "q < h*h", "q ≤ h*h"),
        ("pivot count", "P.card ≤ Fintype.card J", "P.card < Fintype.card J"),
        ("bank count", "U.card ≤ P.card", "U.card < P.card"),
        ("success mass", "13*Fintype.card (Input B)", "14*Fintype.card (Input B)"),
    ],
    "ErasureAcceptance": [
        ("upper query count", "p.cost ≤ 2*q+1", "p.cost ≤ 2*q"),
        ("lower query count", "2*q+1 ≤ p.cost", "2*q+2 ≤ p.cost"),
        ("approximation error", "q^r*Fintype.card Z", "q^r*Fintype.card Z - 1"),
    ],
    "GridAcceptance": [
        ("preselected solution", "(Plan.trials π f)",
         "(fun _ _ => if e : ∃ x : StringOfBits h, Solves G (Block.read out x) "
         "then [Classical.choose e] else [])"),
        ("exceptional fraction", "8*bad.card ≤ @Fintype.card D samples",
         "16*bad.card ≤ @Fintype.card D samples"),
        ("success probability", "7*Fintype.card", "8*Fintype.card"),
        ("learner probability", "2*Fintype.card (Tape k)", "1*Fintype.card (Tape k)"),
        ("output size", "t.leaves ≤ n^r ∧ n*", "t.leaves ≤ n^(r+1) ∧ n*"),
        ("tree accuracy", "n*(univ.filter fun x => (t.run x != oracle d x)",
         "(n+1)*(univ.filter fun x => (t.run x != oracle d x)"),
    ],
}


def positive(module: str) -> None:
    subprocess.run([*LEAN, "-o", str(OUT / (module + ".olean")), module + ".lean"],
                   cwd=BASE, check=True)


def negative(module: str) -> None:
    source = (BASE / (module + ".lean")).read_text(encoding="utf-8")
    imports, body = source.split("\n\n", 1)
    if not all(line.startswith("import ") for line in imports.splitlines()):
        raise RuntimeError(f"unexpected imports in {module}")
    body = "\n".join(line for line in body.splitlines()
                     if not line.startswith("#print axioms ")) + "\nend\n"
    lines = [imports, ""]
    ranges = []
    for number, (name, old, new) in enumerate(CASES[module]):
        if body.count(old) != 1:
            raise RuntimeError(f"expected exactly one occurrence of {old!r}")
        ns = "Negative" + str(number)
        lines.append("namespace " + ns)
        start = "\n".join(lines).count("\n") + 2
        changed = body.replace(old, new)
        lines.append(changed)
        ranges.append((name, start, start + changed.count("\n")))
        lines.append("end " + ns)
    with NamedTemporaryFile("w", prefix="ProbeChanges", suffix=".lean", dir=BASE,
                            encoding="utf-8") as temp:
        temp.write("\n".join(lines) + "\n")
        temp.flush()
        run = subprocess.run([*LEAN, "--json", temp.name], cwd=BASE,
                             capture_output=True, text=True)
    if run.returncode != 1 or run.stderr.strip():
        raise RuntimeError(f"unexpected Lean result {run.returncode}\n"
                           f"{run.stderr}\n{run.stdout[-2500:]}")
    hits = set()
    for line in run.stdout.splitlines():
        message = json.loads(line)
        if message["severity"] != "error":
            continue
        pos = message["pos"]["line"]
        owners = [name for name, lo, hi in ranges if lo <= pos < hi]
        msg = message["data"].lower()
        if len(owners) != 1 or not any(m in msg for m in ("type mismatch", "unsolved goals")):
            raise RuntimeError(f"unexpected diagnostic at {pos}\n{message['data'][:1500]}")
        if "type mismatch" in msg:
            hits.add(owners[0])
    for name, _, _ in ranges:
        if name not in hits:
            raise RuntimeError(f"no type mismatch in {name}\n{run.stdout[-1500:]}")
        print(f"{module} rejected change to {name}", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=tuple(CASES) + ("replay",),
                        help="run one part on an existing build")
    args = parser.parse_args()
    for module in CASES:
        if args.only in (None, module):
            positive(module)
            negative(module)
    if args.only in (None, "replay"):
        subprocess.run([*LEAN, "--run", "Replay.lean", "probes"], cwd=BASE, check=True)


if __name__ == "__main__":
    main()
