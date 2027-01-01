"""Construct a closed manifest for the independent Lean kernel replay.

Use a search path containing only pinned external dependencies. No project
object is imported as a trusted module by the replay.
"""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

PAPER = Path(__file__).resolve().parents[1]
PROBLEM = PAPER.parent
PROJECT = PROBLEM / "monotonicity" / "lean"
KERNEL = PAPER / "kernel" / "Replay.lean"
TARGETS = ("First", "Check", "Comparison.EncounterMin", "Comparison.FromClock", "Comparison.Settlement", "Comparison.ClockTest", "Comparison.ShorterBudget",
           "Comparison.Earlier", "Comparison.RaceSupport", "ClockSixtyFiveComparison",
           "ClockSixtyFiveScope", "VerifiedScope")


def files(name):
    if not re.fullmatch(r"(?:(?:Prophet58|Comparison|Lag)\.)?[A-Za-z0-9_]+", name):
        raise ValueError(name)
    if name.startswith("Prophet58."):
        root = PROJECT
    elif name.startswith("Lag."):
        root = PROBLEM / "adaptive-mesh" / "anc"
    elif name == "Check":
        root = PROBLEM / "uniform-lower-bound" / "anc"
    else:
        root = PAPER / "anc"
    return root, name.replace(".", "/")


def sources(target):
    order, visiting = {}, set()

    def visit(n):
        if n.startswith("Mathlib.") or n in order:
            return
        if n in visiting:
            raise ValueError("cycle at "+n)
        visiting.add(n)
        root, leaf = files(n)
        data = (root / (leaf+".lean")).read_bytes()
        imports = re.findall(r"^import ([\w.]+)\s*$", data.decode(), re.M)
        for parent in imports:
            visit(parent)
        visiting.remove(n)
        order[n] = imports, hashlib.sha256(data).hexdigest()
    visit(target)
    return order


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("objects", type=Path)
    parser.add_argument("base", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("mode", choices=("inventory", "replay"))
    parser.add_argument("--target", default="First", choices=TARGETS)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    plan = []
    receipts = []
    for name, (parents, digest) in sources(args.target).items():
        root, leaf = files(name)
        obj = (args.base if root == PROJECT else args.objects).resolve() / (leaf+".olean")
        if not obj.is_file():
            raise FileNotFoundError(obj)
        plan.append(f"{name}\t{obj}\t{' '.join(parents)}\n")
        receipts.append(f"{digest}  {leaf}.lean")
    for path in [KERNEL, *(PROJECT/k for k in ("lean-toolchain","lake-manifest.json","lakefile.toml"))]:
        receipts.append(hashlib.sha256(path.read_bytes()).hexdigest()+"  "+path.name)
    inventory = out / "inventory.txt"
    inventory.write_text("\n".join(sorted(receipts))+"\n")
    print("Target", args.target, "source modules", len(plan), flush=True)
    print("Inventory", hashlib.sha256(inventory.read_bytes()).hexdigest(), flush=True)
    manifest = out / "manifest.tsv"
    manifest.write_text("".join(plan))
    subprocess.run(["lean", "-s65536", "-j1", "--run", str(KERNEL),
                    args.mode, str(manifest)], check=True)


if __name__ == "__main__":
    main()
