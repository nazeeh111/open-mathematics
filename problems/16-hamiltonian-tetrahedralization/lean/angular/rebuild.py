"""Rebuild the spatial charge proofs and their project imports with Lean 4.19.

Run from the geometry package using lake env; see README.md. Only
Lean, the existing Mathlib environment and Python's standard library
are required. Do not point --out at the source tree.
"""
import argparse
from pathlib import Path
import os
import re
import subprocess as sp

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
TREES = [HERE / "src", HERE, LEAN, LEAN / "geometry"]


def find_source(name):
    matches = [d/(name+".lean") for d in TREES if (d/(name+".lean")).is_file()]
    if len(matches) > 1:
        raise ValueError(f"Multiple project sources for {name}")
    return matches[0] if matches else None


def build_order():
    done = set()
    active = set()
    result = []

    def visit(name):
        if name in done:
            return
        if name in active:
            raise ValueError(f"Import cycle at {name}")
        path = find_source(name)
        if path is None:
            if name.split(".")[0] not in {"Mathlib", "Std", "Init", "Lean", "Batteries", "Aesop", "Qq"}:
                raise ValueError(f"Missing project source {name}")
            return
        active.add(name)
        body = path.read_text()
        for child in re.findall(r"^import\s+([.\w]+)", body, re.M):
            visit(child)
        active.remove(name)
        done.add(name)
        result.append(path)
    visit("ImportAngles")
    return result


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="new or empty output directory")
    parser.add_argument("--lean", default="lean", help="Lean executable in the Mathlib environment")
    parser.add_argument("--list", action="store_true", help="only show the ordered project sources")
    opt = parser.parse_args()
    sources = build_order()
    if opt.list:
        print(*(str(p.relative_to(LEAN)) for p in sources), sep="\n")
        return
    folder = opt.out.resolve()
    folder.mkdir(exist_ok=True, parents=True)
    if any(folder.iterdir()):
        raise SystemExit(f"Choose an empty output directory, found entries in {folder}")
    version = sp.check_output([opt.lean, "--version"], text=True)
    if "version 4.19.0," not in version:
        raise SystemExit(version)
    print(version.strip(), flush=True)
    base = os.environ.get("LEAN_PATH", "")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(folder), base]))
    for i, source in enumerate(sources, 1):
        print(i, len(sources), source.name, flush=True)
        log = folder/(source.stem+".log")
        command = [opt.lean, "--trust=0", "-j1", "-s", "40000", "-DwarningAsError=true",
                   "-R", str(source.parent), str(source), "-o", str(folder/(source.stem+".olean"))]
        with log.open("w") as writer:
            rc = sp.run(command, env=env, stdout=writer, stderr=sp.STDOUT).returncode
        report = log.read_text()
        if rc != 0 or re.search(r"\b(?:warning|error):|sorryAx|ofReduceBool", report):
            raise SystemExit(report[-1800:])
    import sys
    sp.run([sys.executable, "-B", str(HERE / "reports.py"), str(folder),
            str(folder/"ImportAngles.log")], check=True)


if __name__ == "__main__":
    run()
