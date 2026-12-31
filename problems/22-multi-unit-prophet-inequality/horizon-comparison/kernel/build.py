"""Build a source closure with Lean, with no prebuilt project objects on the path.
The directory given on the command line must be new. Only dependencies
named in the pinned Lake manifest and the Lean toolchain may be reused.
"""
from pathlib import Path
from runpy import run_path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
driver = run_path(str(HERE / "replay.py"))
project = driver["PROJECT"]


def invoke(cmd, cwd):
    return subprocess.check_output(cmd, cwd=cwd, text=True).strip()


def external():
    version = invoke(["lean", "--version"], project)
    toolchain = (project/"lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {toolchain}," not in version and f"version {toolchain} " not in version:
        raise ValueError("wrong toolchain "+version)
    print(version, flush=True)
    manifest = json.loads((project/"lake-manifest.json").read_text())
    for p in manifest["packages"]:
        folder = project / manifest["packagesDir"] / p["name"]
        rev = invoke(["git", "rev-parse", "HEAD"], folder)
        if rev != p["rev"]:
            raise ValueError(f"revision mismatch for {folder}")
        subprocess.run(["git", "diff", "--quiet", "HEAD", "--", "*.lean"], cwd=folder, check=True)
        print(p["name"], rev, flush=True)
    raw = invoke(["lake", "env", "printenv", "LEAN_PATH"], project)
    paths = [(project/k).resolve() for k in raw.split(os.pathsep) if k]
    paths = [k for k in paths if not k.is_relative_to(project/".lake/build")]
    if any((k/"Prophet58").exists() or (k/"Comparison").exists() for k in paths):
        raise ValueError("project modules on external path")
    return os.pathsep.join(map(str, paths))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=driver["TARGETS"])
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    order = driver["sources"](args.target)
    dependencies = external()
    out = args.directory.resolve()
    out.mkdir(parents=True, exist_ok=False)
    logs = out/"logs"
    logs.mkdir()
    obj = out/"objects"
    obj.mkdir()
    env = dict(os.environ, LEAN_PATH=str(obj)+os.pathsep+dependencies)
    records = []
    def verify_bindings():
        if driver["sources"](args.target) != order:
            raise ValueError("source changed during the build")
        for row in records:
            if hashlib.sha256((obj/row["object"]).read_bytes()).hexdigest() != row["object_sha256"]:
                raise ValueError("compiled object changed for "+row["name"])

    for i,(name,(parents,digest)) in enumerate(order.items(),1):
        root, leaf = driver["files"](name)
        source = root/(leaf+".lean")
        dst = obj/(leaf+".olean")
        dst.parent.mkdir(exist_ok=True, parents=True)
        if hashlib.sha256(source.read_bytes()).hexdigest() != digest:
            raise ValueError("changed source "+name)
        log = logs/(name+".log")
        print(f"Compiling {i}/{len(order)} {name}", flush=True)
        with log.open("w") as output:
            run = subprocess.run(["lean","-j1","-s65536","--root="+str(root),
                                  "-o", dst, source], cwd=project, env=env,
                                 stdout=output, stderr=subprocess.STDOUT)
        words = log.read_text()
        if run.returncode or re.search(r"error:|sorryAx|trustCompiler|declaration uses .sorry.",words):
            raise ValueError(f"{name} failed, see {log}")
        if hashlib.sha256(source.read_bytes()).hexdigest() != digest:
            raise ValueError("changed source "+name)
        records.append(dict(name=name, parents=parents, source=leaf+".lean",
                            source_sha256=digest, object=leaf+".olean",
                            object_sha256=hashlib.sha256(dst.read_bytes()).hexdigest()))
        (out/"compiled.json").write_text(json.dumps(records,indent=2)+"\n")
    verify_bindings()
    record = (out/"compiled.json").read_bytes()
    print("Source and object inventory", hashlib.sha256(record).hexdigest(), flush=True)
    subprocess.run([sys.executable, "-I", "-B", HERE/"replay.py", obj, obj, out/"kernel",
                    "replay","--target",args.target], cwd=project, check=True,
                   env=dict(os.environ, LEAN_PATH=dependencies))
    verify_bindings()
    if (out/"compiled.json").read_bytes() != record:
        raise ValueError("inventory was modified during replay")
    (out/"checked.json").write_bytes(record)
    print(f"Verified {len(records)} source and output pairs before and after kernel replay.", flush=True)


if __name__ == "__main__":
    main()
