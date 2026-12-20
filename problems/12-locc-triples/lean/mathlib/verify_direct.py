"""Clean build and kernel replay for the physical ququart theorem.

Run from this directory with 'lake env python3 verify_direct.py' after
populating the pinned mathlib cache.  No network operations occur here.
"""

import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
THEOREMS = [
    "LOCC.amplitudes_discriminated",
    "LOCC.ququart_discrimination",
    "LOCC.Six.both_initiators",
    "LOCC.Six.ququart_LOCC",
    "LOCC.bell_protocols",
    "LOCC.duplicate_impossible",
]
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}


def run(cmd, env):
    result = subprocess.run(
        cmd,
        env=env,
        check=False,
        cwd=ROOT,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if "PANIC" in result.stdout:
        raise RuntimeError(f"Lean reported a panic in {cmd[0]}")
    return result.stdout


def modules():
    """Topological order of local imports, starting from the acceptance file."""
    seen, visiting = set(), set()
    files = {p.stem: p for p in ROOT.glob("*.lean")}

    def visit(name):
        if name in seen:
            return
        if name in visiting:
            raise ValueError(f"Cyclic local import at {name}")
        visiting.add(name)
        for line in files[name].read_text().splitlines():
            if not line.startswith("import "):
                continue
            for child in line.split()[1:]:
                if child in files:
                    yield from visit(child)
        visiting.remove(name)
        seen.add(name)
        yield name

    yield from visit("AcceptanceDirect")


def check():
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    revision = next(
        pkg["rev"] for pkg in manifest["packages"] if pkg["name"] == "mathlib"
    )
    if revision != MATHLIB:
        raise ValueError("Wrong mathlib revision in manifest")
    env = os.environ.copy()
    version = run(["lean", "--version"], env)
    if not re.search(r"version 4\.19\.0[,)]", version):
        raise ValueError("Use the pinned Lean 4.19.0 toolchain")
    env["LEAN_NUM_THREADS"] = "1"
    deps = []
    for pkg in manifest["packages"]:
        checkout = ROOT / manifest["packagesDir"] / pkg["name"]
        print(f"Checking dependency {pkg['name']}", flush=True)
        actual = run(["git", "-C", str(checkout), "rev-parse", "HEAD"], env)
        if actual.strip() != pkg["rev"]:
            raise ValueError(f"{pkg['name']} checkout differs from the manifest")
        deps.append(checkout / ".lake/build/lib/lean")

    order = list(modules())
    sources = [ROOT / f"{name}.lean" for name in order]
    sources.extend(ROOT / f for f in (
        "ReplayDirect.lean", "verify_direct.py", "lean-toolchain",
        "lakefile.toml", "lake-manifest.json",
    ))

    def digest():
        h = hashlib.sha256()
        for source in sorted(sources):
            h.update(source.name.encode() + b"\0" + source.read_bytes() + b"\0")
        return h.hexdigest()

    initial = digest()
    print(f"Local sources ({len(order)} modules) SHA-256 {initial}", flush=True)
    # A sandbox may allow deleting generated files but forbid removing their
    # empty directory. Keep proof failures fatal and check cleanup separately.
    with tempfile.TemporaryDirectory(
        prefix="ququart-lean-", dir=ROOT / ".lake", ignore_cleanup_errors=True
    ) as build:
        env["LEAN_PATH"] = os.pathsep.join([build, *(str(p) for p in deps)])
        for name in order:
            print(f"Checking {name}", flush=True)
            out = run(
                [
                    "lean",
                    "-j1",
                    "-DwarningAsError=true",
                    "-o",
                    f"{build}/{name}.olean",
                    f"{name}.lean",
                ],
                env,
            )
            for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out):
                extra = {n.strip() for n in group.split(",") if n.strip()} - ALLOWED
                if extra:
                    raise ValueError(f"{name} has unapproved dependencies {extra}")
        report = run(
            [
                "lean",
                "-j1",
                "-DwarningAsError=true",
                "--run",
                "ReplayDirect.lean",
                "AcceptanceDirect",
                *THEOREMS,
            ],
            env,
        )
        for name in THEOREMS:
            if f"Kernel replay passed for {name}" not in report.splitlines():
                raise RuntimeError(f"Missing replay result for {name}")
        if digest() != initial:
            raise RuntimeError("Verification inputs changed during the build")
    leftover = Path(build)
    if leftover.exists():
        if any(leftover.iterdir()):
            raise RuntimeError("Temporary build files were not removed")
        print(f"Empty build directory retained: .lake/{leftover.name}", flush=True)
    print("All protocol theorems and controls passed.", flush=True)


if __name__ == "__main__":
    check()
