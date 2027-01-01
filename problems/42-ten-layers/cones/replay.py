#!/usr/bin/env python3
"""Independent checks of the full-cone examples and ten-wire lower bound. Run without -O on Python 3.10+."""
import argparse
import hashlib
import subprocess
import sys
from functools import partial
from pathlib import Path

if not __debug__ or sys.version_info < (3, 10):
    sys.exit("Use Python 3.10 or newer without -O.")

import audit
import openings
import trees
from openings import HERE, packed, read, require

ROOT = HERE.parent
TABLE = [
    ("cycle6.txt", 6, 5, 12,
     (27, 18, 11, 8, 7), (1,), False),
    ("cycle10.txt", 10, 8, 34,
     (243, 123, 65, 38, 25, 20, 15, 11), (1, 2), False),
    ("eight10.txt", 10, 7, 31,
     (243, 108, 61, 38, 22, 14, 11), (), False),
    ("order124.txt", 18, 11, 85,
     (19683, 5778, 2339, 1004, 385, 156, 101, 57, 36, 27, 19), (1, 2, 4), True),
    ("order142.txt", 18, 11, 88,
     (19683, 5778, 2150, 825, 372, 180, 105, 60, 42, 27, 19), (1, 4, 2), True),
]
FILES = ["replay.py", "audit.py", "openings.py", "trees.py", "ten.xz", "generate.py",
         "moments.py", "../check.py", "../networks/17.txt", "../networks/18.txt"]
FILES += [row[0] for row in TABLE]


def scalar(n, depth, file):
    subprocess.run([sys.executable, "-B", ROOT / "check.py", str(n), str(depth), file],
                   check=True)


def reference(n, depth, count):
    file = ROOT / "networks" / f"{n}.txt"
    rows = read(file.read_text(encoding="ascii"), n, depth)
    require(sum(map(len, rows)) == count, "wrong reference size")
    packed(n, rows)
    scalar(n, depth, file)


def both(data):
    name, n, depth = data[:3]
    openings.witness(*data)
    sys.stdout.flush()
    scalar(n, depth, HERE / name)


def signature():
    result = hashlib.sha256()
    for name in FILES:
        result.update(name.encode("ascii") + b"\0")
        result.update(hashlib.sha256((HERE / name).read_bytes()).digest())
    return result.hexdigest()


def progress(path, names):
    if path is None:
        return 0
    require(not path.is_symlink(), "use a regular checkpoint file")
    checksum = signature()
    if path.exists():
        require(path.is_file(), "checkpoint is not a file")
        raw = path.read_bytes()
        require(raw.endswith(b"\n"), "incomplete checkpoint")
        lines = raw.decode("ascii").splitlines()
        require(lines and lines[0] == checksum, "checkpoint files changed")
        require(lines[1:] == names[:len(lines)-1], "checkpoint out of sequence")
        return len(lines)-1
    with path.open("x", encoding="ascii") as out:
        print(checksum, file=out)
    return 0


def replay(path=None):
    jobs = [("strides", openings.classify), ("cases", audit.case_audit),
            ("physical", audit.physical_cases), ("trees", trees.verify), ("corruption", audit.damage),
            ("reconstruction", audit.recover),
            ("reference-17", partial(reference, 17, 10, 74)),
            ("reference-18", partial(reference, 18, 11, 78))]
    jobs += [(row[0], partial(both, row)) for row in TABLE]
    done = progress(path, [key for key, action in jobs])
    if done:
        print(f"Trusting {done-1} earlier checks. Repeating {jobs[done-1][0]}.")
    for i in range(max(0, done-1), len(jobs)):
        name, action = jobs[i]
        sys.stdout.flush()
        action()
        sys.stdout.flush()
        if path is not None and i >= done:
            with path.open("a", encoding="ascii") as out:
                print(name, file=out)
    trusted = max(0, done-1)
    print(f"Passed {len(jobs)-trusted} checks in this run. Trusted {trusted} earlier checks.")
    print("The lower bound checked here is for ten wires with full cones only.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--state", type=Path, help="optional trusted local progress file")
    replay(parser.parse_args().state)
