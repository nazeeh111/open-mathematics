"""Replay the project certificates. Run with Python 3.10+.

All paths are resolved from the file. This never downloads anything.
"""
import argparse
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import mkstemp

HERE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def execute(*args):
    output = subprocess.check_output(args, cwd=HERE, text=True)
    return output.strip()


def replay(file, *args):
    return execute(sys.executable, "-B", file+".py", *args)


def saved(name):
    return json.loads((HERE/(name+".json")).read_text())


def basic():
    for name in ("compass", "band", "sectors", "switches", "arms",
                 "wave", "walk", "propagate", "residue", "orbit", "sizes", "census"):
        require(json.loads(replay(name)) == saved(name), name)
        print("Matched", name, flush=True)
    require(replay("sharp") == (HERE.parent/"lean/Sharp.lean").read_text().strip(), "Sharp.lean")
    require(replay("examples") == (HERE.parent/"lean/Examples.lean").read_text().strip(), "Examples.lean")
    print("Matched the witness tables for all 22 orbit sizes", flush=True)
    print(replay("crosscheck"), flush=True)
    print(replay("algebraic_test"), flush=True)


def graphs():
    for name in ("root11", "root5"):
        record = saved(name)
        path = HERE/(name+".bin.gz")
        actual = json.loads(replay("graph", "--instance", name, path))
        require(actual == dict(vertices=record["sizes"][-1], edges=record["edges"],
                               instance=name, sha256=record["sha256"]), name)
        word = gzip.decompress(path.read_bytes())
        require([word.count(k) for k in range(6)] == record["label_counts"], "label counts")
        print("Checked", name, actual["vertices"], "points", actual["edges"],
              "unit edges", flush=True)


def compiled(source, target):
    # The disposable executable is created privately and removed on exit.
    fd, path = mkstemp(prefix="plane-six-", dir=HERE)
    os.close(fd)
    try:
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                        "-Wall", "-Wextra", "-Werror", str(HERE/source),
                        "-o", path], cwd=HERE, check=True)
        result = json.loads(replay(target, path))
        require(result == saved(target), target)
        if target=="stars":
            print("Recomputed",result["degree_edge_checks"],"cases,",result["edges"],"edges",flush=True)
        else:
            print("Recomputed",result["boxes"],"boxes,",result["n"],"points",flush=True)
    finally:
        Path(path).unlink(missing_ok=True)


def moving():
    compiled("moving.cpp", "stars")
    compiled("tilt.cpp", "points")


def javascript():
    print(execute("node", "census-audit.mjs"), flush=True)
    print(execute("node", "explorer.mjs"), flush=True)
    print(execute("node", "orbit.mjs"), flush=True)
    for file in ("star-audit.mjs","point-audit.mjs"):
        print("Second arithmetic replay", execute("node", file), flush=True)


if __name__ == "__main__":
    groups = dict(basic=basic, graphs=graphs, moving=moving, javascript=javascript)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", nargs="*", help="basic, graphs, moving, javascript (default all)")
    args = parser.parse_args()
    for key in args.group or groups:
        if key not in groups:
            parser.error("unknown group " + key)
        groups[key]()
