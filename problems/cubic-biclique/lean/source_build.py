"""Optional build of all transitive Lean imports from the pinned package sources."""
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import json
import os
import subprocess


ROOT = Path(__file__).resolve().parent
PACKAGES = {
    "Aesop": "aesop", "Batteries": "batteries", "Cli": "Cli",
    "ImportGraph": "importGraph", "LeanSearchClient": "LeanSearchClient",
    "Mathlib": "mathlib", "Plausible": "plausible", "ProofWidgets": "proofwidgets",
    "Qq": "Qq",
}


def file_hash(path):
    return sha256(path.read_bytes()).hexdigest()


def relative(name, suffix):
    return Path(name.replace(".", "/") + suffix)


def make_plan(lean, packages, entry):
    """Parse every header with Lean's import parser. Only toolchain modules are exempt."""
    stock = Path(subprocess.check_output([lean, "--print-libdir"], cwd=ROOT, text=True).strip())
    tracked = {}
    for package in PACKAGES.values():
        git = ["git", "-C", str(packages / package), "-c", "core.quotePath=false"]
        tracked[package] = set(subprocess.check_output(
            git + ["ls-files", "--", "*.lean"], text=True).splitlines())

    seen, plan = set(), {}
    cmd = [lean, "-j1", "-DwarningAsError=true", "--run", "ReadImports.lean"]
    with subprocess.Popen(cmd, cwd=ROOT, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          env=dict(os.environ, LEAN_PATH=str(stock))) as parser:
        def visit(name):
            if name in seen:
                return
            seen.add(name)
            head = name.split(".")[0]
            rel = relative(name, ".lean")
            package = PACKAGES.get(head)
            if head in {"Cubic", "Acceptance", "Examples"}:
                path = ROOT / rel
            elif package:
                path = packages / package / rel
                if rel.as_posix() not in tracked[package]:
                    raise RuntimeError(f"Expected a tracked package source at {path}")
            elif (stock / relative(name, ".olean")).is_file():
                return
            else:
                raise RuntimeError(f"Unknown import {name}")
            parser.stdin.write(str(path)+"\n")
            parser.stdin.flush()
            reply = parser.stdout.readline()
            if not reply:
                raise RuntimeError(f"Reading imports failed at {name}")
            imports = reply.split()
            if package:
                children = [i for i in imports if i.split(".")[0] in PACKAGES]
                plan[name] = dict(package=package, dependencies=children,
                                  sha256=file_hash(path), size=path.stat().st_size)
            for child in imports:
                visit(child)
        visit(entry)
        parser.stdin.close()
        if parser.wait():
            raise RuntimeError("Lean import reader failed")
    return plan


COMMON = ["-j1", "-s", "65536"]
MATHLIB = ["-DautoImplicit=false", "-DmaxSynthPendingDepth=3", "-Dpp.unicode.fun=true"]


def build_settings(lean):
    def query(option):
        return subprocess.check_output([lean, option], text=True, cwd=ROOT).strip()

    return {"lean": query("--version"), "prefix": query("--print-prefix"),
            "common": COMMON, "mathlib": MATHLIB,
            "builder_sha256": file_hash(Path(__file__))}


def compile_plan(lean, packages, folder, plan, jobs):
    """Build into an isolated module tree. Verify every completed object before resuming."""
    folder.mkdir(parents=True, exist_ok=True)
    saved = folder / "plan.json"
    record = folder / "built.jsonl"
    objects = folder / "objects"
    stamp = folder / "compiler.json"
    settings = build_settings(lean)
    if saved.exists():
        if not stamp.is_file() or json.loads(stamp.read_text()) != settings:
            raise RuntimeError("Different or missing dependency build settings. Use a new directory.")
        if json.loads(saved.read_text()) != plan:
            raise RuntimeError("Import plan or source digest changed. Use a new directory.")
    else:
        if any(folder.iterdir()):
            raise RuntimeError("Choose an empty directory for the dependency build.")
        stamp.write_text(json.dumps(settings, indent=1, sort_keys=True)+"\n")
        saved.write_text(json.dumps(plan, indent=1, sort_keys=True)+"\n")
    objects.mkdir(exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(objects))
    env.pop("LEAN_SRC_PATH", None)
    graph = {n: set(p["dependencies"]) for n, p in plan.items()}
    order = list(TopologicalSorter(graph).static_order())
    priority = dict.fromkeys(order, 0)
    for n in reversed(order):
        priority[n] += plan[n]["size"] + 3000
        for child in graph[n]:
            priority[child] = max(priority[child], priority[n])

    def check_source(name):
        path = packages / plan[name]["package"] / relative(name, ".lean")
        if file_hash(path) != plan[name]["sha256"]:
            raise RuntimeError(f"Source changed at {path}")
        return path

    def compile_one(name):
        path = check_source(name)
        obj = objects / relative(name, ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        package = plan[name]["package"]
        flags = MATHLIB if package == "mathlib" else []
        cmd = [lean, *COMMON, *flags, "-R", str(packages / package),
               "-o", str(obj), str(path)]
        proc = subprocess.run(cmd, cwd=ROOT, env=env, stdin=subprocess.DEVNULL,
                              text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if proc.returncode or "PANIC at " in proc.stdout:
            raise RuntimeError(f"Failed to compile {name}\n{proc.stdout}")
        check_source(name)
        return dict(module=name, src=plan[name]["sha256"], olean=file_hash(obj))

    prior = {}
    if record.exists():
        for line in record.read_text().splitlines():
            row = json.loads(line)
            prior[row["module"]] = row
    done = set()
    for n in order:
        if n in prior:
            check_source(n)
            obj = objects / relative(n, ".olean")
            if (not graph[n] <= done or prior[n]["src"] != plan[n]["sha256"] or
                    file_hash(obj) != prior[n]["olean"]):
                raise RuntimeError(f"Stale checkpoint at {n}. Use a new directory.")
            done.add(n)
    if done != set(prior):
        raise RuntimeError("Unexpected module in checkpoint")
    pending = set(plan) - done
    print("External imports", len(plan), "verified checkpoints", len(done), flush=True)
    active = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool, record.open("a") as log:
        while pending or active:
            ready = sorted((n for n in pending if graph[n] <= done),
                           key=lambda n: (-priority[n], n))
            for name in ready[:jobs-len(active)]:
                pending.remove(name)
                active[pool.submit(compile_one, name)] = name
            for task in wait(active, return_when=FIRST_COMPLETED).done:
                name = active.pop(task)
                row = task.result()
                print(json.dumps(row, separators=(",", ":")), file=log, flush=True)
                print(f"{len(done)+1}/{len(plan)} {name}", flush=True)
                done.add(name)
    if set(objects.rglob("*.olean")) != {objects / relative(n, ".olean") for n in plan}:
        raise RuntimeError("Unexpected dependency objects")
    if settings != build_settings(lean):
        raise RuntimeError("Compiler settings changed during dependency build")
    print("Dependency sources", dict(Counter(p["package"] for p in plan.values())), flush=True)
    return objects
