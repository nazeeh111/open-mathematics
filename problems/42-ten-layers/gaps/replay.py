#!/usr/bin/env python3
"""Offline checks for gaps in comparator images. Run without -O on Python 3.10+."""
import argparse
import hashlib
import subprocess
import sys
from functools import partial
from pathlib import Path

if not __debug__ or sys.version_info < (3, 10):
    sys.exit("Use Python 3.10 or newer without -O.")

import construction
import tests
from independent import HERE, packed, read, require, witness

ROOT = HERE.parent
FILES = ["replay.py", "independent.py", "construction.py", "tests.py",
         "gap6.txt", "gap10.txt", "gap18.txt", "../check.py",
         "../networks/17.txt", "../networks/18.txt"]
TABLE = [
    (6, 5, 3, 12, (27, 18, 13, 9, 7)),
    (10, 8, 4, 32, (243, 108, 60, 46, 30, 22, 15, 11)),
    (18, 11, 5, 83, (19683, 3888, 1200, 504, 346, 180, 113, 63, 42, 27, 19)),
]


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
    n, depth = data[:2]
    witness(*data)
    sys.stdout.flush()
    scalar(n, depth, HERE / f"gap{n}.txt")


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
    jobs = [("images", tests.small), ("corruption", tests.damage),
            ("coexistence", tests.four), ("subsets", tests.capacities),
            ("insertions", construction.audit),
            ("reference-17", partial(reference, 17, 10, 74)),
            ("reference-18", partial(reference, 18, 11, 78))]
    jobs += [(f"gap-{row[0]}", partial(both, row)) for row in TABLE]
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
    print(f"Passed all {len(jobs)} checks.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--state", type=Path, help="optional trusted local progress file")
    replay(parser.parse_args().state)
