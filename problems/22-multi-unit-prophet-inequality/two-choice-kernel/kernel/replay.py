"""Replay the two-choice proof. Run inside monotonicity/lean with lake env."""
from hashlib import sha256
from pathlib import Path
from subprocess import Popen, STDOUT, PIPE, run
from tempfile import NamedTemporaryFile
import os
import re
import sys

PIN = "7c0f057c2f7ebcb952ebe3146d145da29036bec93014e595839940fd00541b52"
HERE = Path(__file__).resolve().parent
LIB = Path.cwd().resolve()
BUILD = LIB / ".lake/build/lib/lean"
GOAL = LIB.parent.parent / "two-choice-kernel/anc/Check.lean"
ENTRY = "Prophet58.PairComplete"
ENV = {**os.environ, "LEAN_NUM_THREADS": "1"}
ENV["LEAN_PATH"] = os.pathsep.join([str(BUILD), ENV.get("LEAN_PATH", "")])


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def closure():
    files = {}
    order = {}
    parents = set()
    visiting = set()

    def visit(name):
        if name.startswith("Mathlib."):
            parents.add(name)
            return
        if name in order:
            return
        need(name not in visiting, "cyclic import " + name)
        need(re.fullmatch(r"Prophet58\.[A-Za-z0-9_]+", name), name)
        visiting.add(name)
        leaf = name.replace(".", "/") + ".lean"
        data = (LIB / leaf).read_bytes()
        files[leaf] = data
        imports = re.findall(r"^import ([\w.]+)\s*$", data.decode(), re.M)
        for dep in imports:
            visit(dep)
        order[name] = imports
        visiting.remove(name)

    visit(ENTRY)
    need(len(order) == 116 and len(parents) == 31, "source import closure")
    for f in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        files[f] = (LIB / f).read_bytes()
    files["Check.lean"] = GOAL.read_bytes()
    files["Replay.lean"] = (HERE / "Replay.lean").read_bytes()
    source, split, _ = files["Check.lean"].partition(b"\n#check ")
    need(split and source.startswith(b"import Prophet58.PairComplete\n"), "application")
    need(b"theorem direct_drop " in source, "missing direct theorem")
    application = (HERE / "PairGoal.lean").read_bytes()
    need(application.startswith(source + b"\n"), "the direct statements changed")
    files["PairGoal.lean"] = application
    source = application
    manifest = "".join(sha256(data).hexdigest() + "  " + file + "\n"
                       for file, data in sorted(files.items()))
    need(sha256(manifest.encode()).hexdigest() == PIN, "source digest")
    return order, source


def command(args):
    p = run(["lean", "-j1", *args], env=ENV, text=True, capture_output=True)
    if p.stdout or p.stderr:
        print(p.stdout + p.stderr, end="", flush=True)
    p.check_returncode()
    need(not p.stderr and not re.search(r"warning:|error:|sorryAx|PANIC|uncaught exception", p.stdout), "Lean diagnostic")
    return p.stdout


def check_log(text):
    required = {"Prophet58.IID." + name for name in
                ("two_choice", "two_decreasing", "two_requested", "two_seeded",
                 "two_limit", "direct_eq", "direct_drop", "strict_original", "separate_seeds")}
    required.add("Prophet58.Band.checked")
    names = re.findall(r"^Accepted (\S+)$", text, re.M)
    need(len(names) == len(required) and set(names) == required, "missing theorem")
    need("Checked 117/117 through PairGoal\n" in text, "missing application")
    need(not re.search(r"warning:|error:|sorryAx|PANIC|uncaught exception", text), "unexpected diagnostic")
    axioms = re.findall(r"^Axioms #\[([^\]]+)\]$", text, re.M)
    expected = {"propext", "Classical.choice", "Quot.sound"}
    need(len(axioms) == 1 and set(axioms[0].split(", ")) == expected, "axioms")
    need(text.endswith("Two-choice kernel replay passed\n"), "missing conclusion")


def main():
    need(sys.argv[1:] in ([], ["--sources"]), "usage: replay.py [--sources]")
    order, source = closure()
    print("Matched 116 project sources, the direct application and version pins", flush=True)
    if sys.argv[1:]:
        return
    need(command(["--version"]).startswith("Lean (version 4.19.0,"), "Lean version")
    need(BUILD.is_dir(), "build Prophet58.PairComplete first")
    rows = []
    for name, imports in order.items():
        path = BUILD / (name.replace(".", "/") + ".olean")
        need(path.is_file() and path.resolve().is_relative_to(BUILD.resolve()), str(path))
        rows.append((name, path, imports))
    replay = HERE / "Replay.lean"
    with NamedTemporaryFile(suffix=".olean") as obj_file, NamedTemporaryFile(suffix=".tsv") as table:
        consumer = HERE / "PairGoal.lean"
        obj = Path(obj_file.name).resolve()
        command(["-DElab.async=false", "--root=" + str(HERE), "-o", obj, consumer])
        need(consumer.read_bytes() == source and obj.is_file(), "compiling application")
        print("Compiled the direct application", flush=True)
        rows.append(("PairGoal", obj, [ENTRY]))
        manifest = Path(table.name).resolve()
        lines = []
        for name, path, imports in rows:
            need(not any(c in str(path) for c in "\t\r\n"), "invalid path")
            lines.append(f"{name}\t{path}\t{' '.join(imports)}\n")
        manifest.write_text("".join(lines))
        inventory = command(["--run", replay, "inventory", manifest])
        need(inventory.strip() == "All 117 objects have the expected direct imports", "inventory")
        # Recheck every mathematical declaration. Allow progress output
        # through the pipe so long arithmetic proofs can be identified.
        args = ["lean", "-j1", "--run", replay, "replay", manifest]
        log = []
        with Popen(args, env=ENV, stdout=PIPE, stderr=STDOUT, text=True) as proc:
            for line in proc.stdout:
                print(line, end="", flush=True)
                log.append(line)
        need(proc.returncode == 0, "kernel replay failed")
        check_log("".join(log))
    need(closure() == (order, source), "sources changed during replay")
    print("Source check repeated after replay", flush=True)


if __name__ == "__main__":
    main()
