#!/usr/bin/env python3
"""Compile the local dependency closure and replay all local proofs.

Run through check.sh for a clean verification with the project's toolchain.
Python only orchestrates Lean. No Python result is an input to a proof.
"""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def digest(source):
    return hashlib.sha256(source.read_bytes()).hexdigest()


def dependencies(root):
    order = []
    stack = set()

    def visit(name):
        if name in order:
            return
        if name in stack:
            raise RuntimeError(f"cyclic import {name}")
        stack.add(name)
        path = HERE / (name + ".lean")
        source = path.read_text(encoding="utf-8")
        forbidden = re.compile(r"\b(axiom|sorry|sorryAx|admit|native_decide|bv_decide|unsafe|"
                               r"implemented_by|extern|ofReduceBool|trustCompiler)\b")
        if forbidden.search(source):
            raise RuntimeError(f"inspect forbidden source token in {name}")
        for dep in re.findall(r"^import\s+([A-Za-z0-9_.]+)", source, re.M):
            if dep.split(".")[0] not in ("Lean", "Mathlib", "Std", "Init"):
                visit(dep)
        order.append(name)
        stack.remove(name)

    for name in root:
        visit(name)
    return order


def run(command, env):
    result = subprocess.run(command, env=env, cwd=HERE, check=False, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if re.search(r"\b(error|warning):|sorryAx|PANIC|uncaught exception", result.stdout):
        raise RuntimeError("diagnostic in successful command")
    return result.stdout


def manifest(order):
    names = [m + ".lean" for m in order] + [
        "Replay.lean", "roots.txt", "check.sh", "verify.py", "lean-toolchain",
        "lakefile.toml", "lake-manifest.json",
    ]
    return {n: digest(HERE / n) for n in sorted(names)}


def require_inputs(order, expected):
    now = manifest(order)
    if now != expected:
        raise RuntimeError("input changed during verification")
    lines = "".join(f"{h}  {n}\n" for n, h in now.items()).encode()
    if lines != (HERE / "sources.sha256").read_bytes():
        raise RuntimeError("input checksums differ from sources.sha256")
    return hashlib.sha256(lines).hexdigest()


def fresh_env(out, env):
    return dict(env, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(
        [str(out), env.get("LEAN_PATH", "")]))


def compile_module(compiler, env, out, name, expected):
    source = HERE / (name + ".lean")
    obj = out / (name + ".olean")
    if obj.exists():
        raise RuntimeError("unexpected object before clean build: " + name)
    if digest(source) != expected:
        raise RuntimeError("source changed before build: " + name)
    print(f"Checking {name}", flush=True)
    run([compiler, "-DwarningAsError=true", "-o", str(obj), source.name], env)
    if digest(source) != expected:
        raise RuntimeError("source changed during build: " + name)
    return digest(obj)


def audit(compiler, env, order, expected):
    roots = [line.strip() for line in (HERE / "roots.txt").read_text().splitlines() if line.strip()]
    if not roots or len(set(roots)) != len(roots):
        raise RuntimeError("theorem names must be nonempty and unique")
    require_inputs(order, expected)
    replay = run([compiler, "-DwarningAsError=true", "--run", "Replay.lean",
                  "Acceptance", *roots], env)
    if f"across {len(order)} project modules" not in replay:
        raise RuntimeError("compiled imports and source import graph disagree")
    if re.findall("^Kernel replay passed for (.+)$", replay, re.M) != roots:
        raise RuntimeError("incomplete kernel replay")
    print("Final input SHA-256", require_inputs(order, expected), flush=True)
    return len(roots)


def main():
    compiler = "lean"
    version = run([compiler, "--version"], os.environ)
    if "version 4.19.0," not in version:
        raise RuntimeError("Lean 4.19.0 is required")
    order = dependencies(["Acceptance"])
    expected = manifest(order)
    print("Initial input SHA-256", require_inputs(order, expected), flush=True)
    (HERE / ".lake").mkdir(exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix="audit.", dir=HERE / ".lake"))
    env = fresh_env(stage, os.environ)
    objects = {}
    for name in order:
        objects[name] = compile_module(compiler, env, stage, name, expected[name + ".lean"])
    count = audit(compiler, env, order, expected)
    for name, h in objects.items():
        if digest(stage / (name + ".olean")) != h:
            raise RuntimeError("object changed during verification: " + name)
    print(f"Verified {count} roots after a clean build of {len(order)} project modules.")


if __name__ == "__main__":
    main()
