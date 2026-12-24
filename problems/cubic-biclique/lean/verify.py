#!/usr/bin/env python3
"""Rebuild the proof in an empty directory and replay it with the Lean kernel.

Needs Python 3.11+, Git, the pinned Lean on PATH, and pinned Lake packages.
The default build is clean. An explicit --resume checks stored object hashes.
"""
from argparse import ArgumentParser
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent


def run(command, **kw):
    result = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, **kw)
    if result.returncode or "PANIC at " in result.stdout:
        raise RuntimeError(f"Failed command {command}\n{result.stdout}")
    return result.stdout.strip()


def libraries(packages):
    """Verify the source pins and restrict imports to their library directories."""
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    result = []
    for dep in manifest["packages"]:
        base = packages / dep["name"]
        git = ["git", "-C", str(base)]
        rev = run(git + ["rev-parse", "HEAD"])
        if dep["rev"] != rev:
            raise RuntimeError(f"Revision mismatch for {dep['name']} at {rev}")
        run(git + ["diff", "--quiet", "HEAD", "--", "*.lean", "*.toml",
                   "lean-toolchain", "lake-manifest.json"])
        result.append(base / ".lake/build/lib/lean")
        if dep["name"] == "mathlib":
            print("Mathlib", rev, flush=True)
    return result


def unit(path):
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def modules(root):
    """Read the explicit one-module-per-line imports in this project."""
    files = sorted((ROOT / "Cubic").rglob("*.lean"))
    files.extend(ROOT / name for name in ["Cubic.lean", "Examples.lean", "Acceptance.lean"])
    sources = {unit(p): p for p in files}
    deps = {}

    def visit(name):
        if name in deps:
            return
        source = sources[name].read_text()
        imports = re.findall(r"^import\s+([\w.']+)", source, re.MULTILINE)
        deps[name] = [n for n in imports if n.startswith("Cubic") or n == "Examples"]
        for child in deps[name]:
            visit(child)

    visit(root)
    if root == "Acceptance" and set(sources) != set(deps):
        raise RuntimeError(f"Unreferenced project sources: {set(sources)-set(deps)}")
    return sources, deps


def capture(sources, deps):
    paths = [sources[n] for n in deps] + [ROOT / n for n in
        ("Replay.lean", "ReadImports.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
         "verify.py", "source_build.py")]
    return {path.relative_to(ROOT): path.read_bytes() for path in sorted(paths)}


def input_hash(snapshot):
    hashes = sha256()
    for relative, data in sorted(snapshot.items()):
        hashes.update(relative.as_posix().encode() + b"\0")
        hashes.update(sha256(data).digest())
    return hashes.hexdigest()


def digest(sources, deps):
    return input_hash(capture(sources, deps))


def object_hash(path):
    return sha256(path.read_bytes()).hexdigest()


def build(lean, output, sources, deps, env, jobs, identity, resume, snapshot):
    """Resume only a matching trusted local run, then replay the entire proof."""
    if input_hash(snapshot) != identity["digest"]:
        raise RuntimeError("Build inputs disagree with the project digest")
    fixed = output / "sources"
    fixed.mkdir(exist_ok=resume)
    for rel, data in snapshot.items():
        if rel.suffix == ".lean":
            target = fixed / rel
            if not resume:
                target.parent.mkdir(parents=True, exist_ok=True)
                with target.open("xb") as stream:
                    stream.write(data)
            if target.read_bytes() != data:
                raise RuntimeError(f"Changed source snapshot at {rel}")

    def check_input(rel):
        if (ROOT / rel).read_bytes() != snapshot[rel] or (fixed / rel).read_bytes() != snapshot[rel]:
            raise RuntimeError(f"Source changed at {rel}. Stop editing and use a new directory.")

    record = output / "project.json"
    objects = {n: output / sources[n].relative_to(ROOT).with_suffix(".olean") for n in deps}
    if set(output.rglob("*.olean")) - set(objects.values()):
        raise RuntimeError("Unexpected object in project directory")

    def checkpoint():
        tmp = record.with_suffix(".new")
        tmp.write_text(json.dumps({"inputs": identity, "built": built}, sort_keys=True) + "\n")
        tmp.replace(record)

    def report(name):
        if built[name]["log"]:
            print(built[name]["log"])
        print(f"{len(built)}/{len(deps)} {name}", flush=True)

    built = {}
    if resume:
        data = json.loads(record.read_text())
        if data["inputs"] != identity:
            raise RuntimeError("Changed project, toolchain or import path. Use a new directory.")
        prior = data["built"]
        if set(prior) - set(deps):
            raise RuntimeError("Unknown project module in checkpoint")
        for name in TopologicalSorter(deps).static_order():
            if name not in prior:
                continue
            if not set(deps[name]) <= built.keys() or object_hash(objects[name]) != prior[name]["sha256"]:
                raise RuntimeError(f"Invalid checkpoint at {name}. Use a new directory.")
            check_input(sources[name].relative_to(ROOT))
            built[name] = prior[name]
            report(name)
        print("Verified project checkpoints", len(built), flush=True)
    else:
        checkpoint()

    def check(name):
        source = sources[name].relative_to(ROOT)
        obj = objects[name]
        obj.parent.mkdir(parents=True, exist_ok=True)
        check_input(source)
        log = run(lean + ["-R", str(fixed), "-o", str(obj), str(fixed / source)], env=env)
        check_input(source)
        return {"log": log, "sha256": object_hash(obj)}

    plan = TopologicalSorter({n: set(children) - built.keys() for n, children in deps.items()
                              if n not in built})
    plan.prepare()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        pending = {}
        while plan.is_active():
            for name in sorted(plan.get_ready()):
                pending[pool.submit(check, name)] = name
            for task in wait(pending, return_when=FIRST_COMPLETED).done:
                name = pending.pop(task)
                built[name] = task.result()
                check_input(sources[name].relative_to(ROOT))
                checkpoint()
                report(name)
                plan.done(name)
    if set(built) != set(deps) or set(output.rglob("*.olean")) != set(objects.values()):
        raise RuntimeError("Unexpected project module set")
    for name, obj in objects.items():
        if object_hash(obj) != built[name]["sha256"]:
            raise RuntimeError(f"Project object changed at {name}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--basis", action="store_true",
                        help="check through the supplied-diagonalization version")
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                        help="directory of pinned dependencies with built objects")
    parser.add_argument("--rebuild-deps", type=Path,
                        help="compile the dependency closure from source in a new or resumable directory")
    dirs = parser.add_mutually_exclusive_group()
    dirs.add_argument("--output", type=Path, help="new object directory to retain")
    dirs.add_argument("--resume", type=Path, help="check and reuse a trusted local object directory")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--jobs", type=int, default=1, help="simultaneous Lean processes")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    version = run([args.lean, "--version"])
    expected = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {expected}," not in version:
        raise RuntimeError(f"The proof is pinned to Lean {expected}, found {version}")
    print(version, flush=True)
    libs = libraries(args.packages.resolve())
    entry = "Examples" if args.basis else "Acceptance"
    sources, deps = modules(entry)
    snapshot = capture(sources, deps)
    before = input_hash(snapshot)
    if args.resume:
        out = args.resume.resolve()
        if not (out / "project.json").is_file():
            raise RuntimeError("No project checkpoint at the specified path")
    elif args.output:
        out = args.output.resolve()
        out.mkdir(parents=True, exist_ok=False)
    else:
        (ROOT / ".lake").mkdir(exist_ok=True)
        out = Path(tempfile.mkdtemp(dir=ROOT / ".lake", prefix="replay-"))
    if args.rebuild_deps:
        import source_build
        packages = args.packages.resolve()
        plan = source_build.make_plan(args.lean, packages, entry)
        libs = [source_build.compile_plan(args.lean, packages, args.rebuild_deps.resolve(),
                                          plan, args.jobs)]
        libraries(packages)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, *libs])))
    env.pop("LEAN_SRC_PATH", None)
    lean = [args.lean, "-j2", "-s", "65536", "-DwarningAsError=true"]
    print("Resuming" if args.resume else "Fresh output", out, flush=True)
    print("Source digest", before, flush=True)
    identity = {"digest": before, "version": version, "libraries": list(map(str, libs)),
                "sysroot": run([args.lean, "--print-prefix"])}
    if args.rebuild_deps:
        identity["dependencies"] = object_hash(args.rebuild_deps.resolve() / "built.jsonl")
    build(lean, out, sources, deps, env, args.jobs, identity, bool(args.resume), snapshot)
    replay = out / "sources/Replay.lean"
    if replay.read_bytes() != snapshot[Path("Replay.lean")]:
        raise RuntimeError("Changed replay source")
    log = run(lean + ["--run", str(replay)] + (["basis"] if args.basis else []), env=env)
    print(log, flush=True)
    if f"\n{len(deps)} modules," not in "\n"+log or "Kernel replay passed" not in log:
        raise RuntimeError("Unexpected number of project modules in kernel replay")
    if before != digest(sources, deps):
        raise RuntimeError("Project source changed during verification")
    print("Source digest unchanged", before)


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, OSError, ValueError, KeyError) as exc:
        sys.exit(str(exc))
