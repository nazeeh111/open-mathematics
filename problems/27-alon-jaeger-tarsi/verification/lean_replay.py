"""Compile the AJT verification modules and check their reported axiom sets.

Run inside the pinned mathlib environment described in README.md. Supply
a new output directory, which the script creates. No source is executed
through an interpreter and no in-tree object is used as a local import.
"""

import argparse
import os
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TARGETS = {
    "Transpose": ("WangYang", ("transpose",)),
    "BinaryGrid": ("WangYang", ("binary",)),
    "MatrixTest": ("WangYang", ("lists", "affine", "homogeneous")),
    "Truncation": ("WangYang", ("Killed.map", "killed_drop")),
    "Duality": ("WangYang", ("ambient", "graded")),
    "Replacement": ("Surplus", ("replace_copy", "vanishing_bound", "dual_bound")),
    "Moments": ("Surplus", ("four_moments",)),
    "Sector": ("Surplus", ("incompatible",)),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(module, text):
    ns, names = TARGETS[module]
    want = {f"AJT.{ns}.{name}" for name in names}
    pattern = r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]"
    results = re.findall(pattern, text)
    if len(results) != len(want) or {a for a, _ in results} != want:
        raise RuntimeError(f"Missing or extra audit output for {module}")
    for decl, raw in results:
        extra = {x.strip() for x in raw.split(",")} - ALLOWED
        if extra:
            raise RuntimeError(f"Unexpected axioms in {decl}: {extra}")
    return len(results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "out", type=Path, help="New directory for Lean objects and logs"
    )
    directory = parser.parse_args().out.resolve()
    if {p.stem for p in ROOT.glob("*.lean")} != set(TARGETS):
        raise SystemExit("The list of verification modules has changed.")
    version = subprocess.check_output(["lean", "--version"], text=True)
    print(version.strip(), flush=True)
    if "version 4.19.0," not in version:
        raise SystemExit("Use the pinned Lean version 4.19.0.")
    directory.mkdir()
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(directory), env.get("LEAN_PATH", "")])
    total = 0
    for module in TARGETS:
        filename = ROOT / (module + ".lean")
        cmd = [
            "lean",
            "-j1",
            "-DwarningAsError=true",
            "--root=" + str(ROOT),
            "-o",
            str(directory / (module + ".olean")),
            str(filename),
        ]
        print("Checking", module, flush=True)
        completed = subprocess.run(
            cmd,
            env=env,
            cwd=directory,
            check=False,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        text = completed.stdout
        (directory / (module + ".log")).write_text(text, encoding="utf8")
        print(text, end="", flush=True)
        completed.check_returncode()
        total += check(module, text)
    print(f"Checked {len(TARGETS)} modules and {total} axiom reports.")


if __name__ == "__main__":
    main()
