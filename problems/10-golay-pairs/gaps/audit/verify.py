#!/usr/bin/env python3
"""Run the independent replay in a fresh directory on a little-endian host."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile


def main():
    if not __debug__ or sys.byteorder != "little":
        raise RuntimeError("requires assertions and little-endian uint64_t")
    src = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as workspace:
        directory = Path(workspace)
        evidence = directory/"pinned"
        evidence.mkdir()
        for f in ("small.jsonl", "outer.jsonl", "SmallGaps.lean"):
            shutil.copyfile(src.parent/f, evidence/f)
        for f in ("raw.py", "accel.py", "audit.py", "reconcile.py"):
            shutil.copyfile(src/f, directory/f)

        def run(*args, **kw):
            subprocess.run(args, cwd=directory, check=True, **kw)

        cxx = os.environ.get("CXX", "c++")
        opt = ("-std=c++17", "-O3")
        shared = "-dynamiclib" if sys.platform == "darwin" else "-shared"
        run(cxx, *opt, shared, "-fPIC", src/"linear.cpp", "-o", "linear.so")
        run(cxx, *opt, src/"cover.cpp", "-o", "cover")
        run(sys.executable, "-B", "raw.py")
        run(sys.executable, "-B", "accel.py")
        with (directory/"cover.dat").open() as f, (directory/"cover.out").open("w") as g:
            run("./cover", stdin=f, stdout=g)
        run(sys.executable, "-B", "audit.py", "compare")
        run(sys.executable, "-B", "reconcile.py")
        print("Independent checks passed.")


if __name__ == "__main__":
    main()
