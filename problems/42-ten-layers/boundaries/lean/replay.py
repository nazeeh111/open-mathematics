"""Build each proof with Lean 4.19.0, using an initially empty module directory."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from emit import emit, need

ROOT = Path(__file__).resolve().parent
EXAMPLES = ("marked", "eighteen")
GENERIC = ("first_or_last", "conflict", "no_pair", "no_two_after_filter", "refute", "closed")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def replay(lean, target):
    shutil.copyfile(ROOT / "lean-toolchain", target / "lean-toolchain")
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True)
    need("version 4.19.0," in version, "expected the pinned Lean 4.19.0")
    print(version.strip(), flush=True)
    env = dict(os.environ, LEAN_PATH=str(target))

    def run(name, expected=(), module=False, fail=False):
        cmd = [lean, "-j1"]
        if module:
            cmd.extend(["-o", name + ".olean"])
        out = subprocess.run([*cmd, name + ".lean"], cwd=target, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if fail:
            need(out.returncode != 0 and "error: type mismatch" in out.stdout,
                 "the deliberate index error was not detected")
            print("Rejected the shifted boundary", flush=True)
            return
        if out.returncode:
            raise RuntimeError(out.stdout)
        actual = set()
        for line in out.stdout.splitlines():
            m = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
            need(m is not None and set(m[2].split(", ")) <= ALLOWED, line)
            actual.add(m[1])
        need(actual == set(expected), f"unexpected axiom report for {name}")
        print(name + " passed", flush=True)
        print(out.stdout, end="", flush=True)

    for stem in ("Boundary", "Obstruction", "Paths", "Certified", "Acceptance"):
        shutil.copyfile(ROOT / (stem + ".lean"), target / (stem + ".lean"))
        if stem == "Acceptance":
            run(stem, ["Boundary." + x for x in GENERIC])
        else:
            run(stem, module=True)
    acceptance = (target / "Acceptance.lean").read_text()
    old = "∨ N.uses s.k :="
    need(acceptance.count(old) == 1, "negative test target")
    (target / "Shifted.lean").write_text(acceptance.replace(old, "∨ N.uses (s.k+1) :="))
    run("Shifted", fail=True)
    for stem in EXAMPLES:
        mod = stem.capitalize()
        source = emit(ROOT.parent, stem)
        # The checked-in proofs are readable and can be compiled directly.
        need((ROOT / (mod + ".lean")).read_text() == source, "regenerated proof differs")
        (target / (mod + ".lean")).write_text(source)
        run(mod, [mod + ".impossible"])
    print("Checked both concrete obstructions and the general implication argument")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", default="lean", help="Lean executable")
    args = cli.parse_args()
    exe = shutil.which(args.lean)
    need(exe is not None, "Lean not found")
    with tempfile.TemporaryDirectory(prefix="boundary-") as directory:
        replay(os.path.abspath(exe), Path(directory))
