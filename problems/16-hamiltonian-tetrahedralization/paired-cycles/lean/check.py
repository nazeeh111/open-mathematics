#!/usr/bin/env python3
"""Clean Lean 4.19.0 replay, including a downstream import and axiom checks."""

from argparse import ArgumentParser
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = ["PairedCycleDefs", "PairedCyclePacket", "PairedCycle5",
           "PairedCycle7", "PairedCycles", "Check", "WeakDefs", "WeakRotation",
           "WeakCover5", "WeakCover7", "WeakRouteP", "WeakRouteS", "WeakRouteT",
           "WeakExamples", "WeakCycles", "WeakCheck", "WeakLower", "WeakCatalogue"]
PUBLIC = {
    "Check": ["packet_iff", "fan5", "fan7", "realize5", "realize7", "five_or_seven"],
    "WeakCheck": ["Weak."+name for name in [
        "Row.projections", "allZero", "cover5", "cover7", "fillP", "fillS",
        "fillT", "five", "seven", "five_or_seven", "adjacent7", "fixed7",
        "Examples.first", "Examples.second"]],
    "WeakCatalogue": ["Weak.Examples."+name for name in [
        "twentyOne","selectedCycle","standardCover"]]
}


def replay(dest: Path, lean: str):
    if any(dest.iterdir()):
        raise SystemExit("Pass an empty directory for a clean build.")
    env = dict(os.environ, LEAN_PATH=str(dest))
    shutil.copyfile(HERE / "lean-toolchain", dest / "lean-toolchain")
    version = subprocess.check_output(
        [lean, "--version"], cwd=dest, env=env, text=True).strip()
    print(version, flush=True)
    if not re.search(r"version 4\.19\.0(?:,|\))", version):
        raise SystemExit("This replay uses Lean 4.19.0.")
    for name in MODULES:
        src=HERE / (name+".lean")
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b",
                     src.read_text()):
            raise SystemExit("Unapproved proof escape or declaration in "+src.name)
        shutil.copyfile(src,dest/src.name)
        print("Checking", src.name, flush=True)
        cmd=[lean, "--trust=0", "-j1", "-s", "64000", "-DwarningAsError=true",
             "-o", name+".olean", src.name]
        proc=subprocess.run(cmd, cwd=dest, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
        print(proc.stdout,end="",flush=True)
        proc.check_returncode()
        if name in PUBLIC:
            required={f"'PairedCycles.{t}' does not depend on any axioms" for t in PUBLIC[name]}
            if not required.issubset(proc.stdout.splitlines()):
                raise SystemExit("Incomplete axiom audit")
    print(f"All {len(MODULES)} modules and {sum(map(len,PUBLIC.values()))} axiom reports passed.")


def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("--lean", default=os.environ.get("LEAN","lean"),
                    help="name or path of the Lean 4.19.0 executable")
    ap.add_argument("--output", type=Path, help="retain objects in an empty directory")
    args=ap.parse_args()
    if sys.flags.optimize:
        raise SystemExit("Use Python without optimization flags.")
    lean=shutil.which(args.lean)
    if not lean:
        raise SystemExit("Set LEAN or use --lean to point to the Lean 4.19.0 binary.")
    lean=os.path.abspath(lean)
    for generator in ("generate.py","generate_weak.py"):
        subprocess.run([sys.executable, "-B", str(HERE / generator), "--check"],check=True)
    if args.output is None:
        with tempfile.TemporaryDirectory(prefix="paired-cycles-") as d:
            replay(Path(d),lean)
    else:
        args.output.mkdir(parents=True,exist_ok=True)
        replay(args.output.resolve(),lean)


if __name__=="__main__":
    main()
