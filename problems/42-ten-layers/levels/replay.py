#!/usr/bin/env python3
"""Offline replay for level observations. No installed packages required."""
import argparse
import hashlib
import sys
from functools import partial
from pathlib import Path

if not __debug__ or sys.version_info < (3, 10):
    sys.exit("Run Python 3.10 or newer without -O.")

import results

HERE = Path(__file__).resolve().parent
FILES = ["replay.py", "observations.py", "census.py", "decomposition.py",
         "independent.py", "results.py", "balanced.txt", "two.txt",
         "rebuilt17.txt", "rebuilt18.txt", "../check.py"]
FILES.extend(f"../networks/{n}.txt" for n in range(3, 19))


def signatures():
    h = hashlib.sha256()
    for name in FILES:
        h.update(name.encode() + b"\0")
        h.update(hashlib.sha256((HERE / name).read_bytes()).digest())
    return h.hexdigest()


def replay(path=None):
    jobs = [("gates", results.elementary), ("probes", results.counts)]
    jobs.extend((f"census-{n}-{d}", partial(results.small, n, d))
                for n, d in results.CASES)
    jobs.extend((f"construction-{n}", partial(results.wider, n)) for n in range(3, 19))
    done = 0
    if path is not None:
        names = [key for key, _ in jobs]
        checksum = signatures()
        if path.exists():
            blob = path.read_bytes()
            if not blob.endswith(b"\n"):
                sys.exit("Incomplete checkpoint line. Use a fresh path.")
            rows = blob.decode("ascii").splitlines()
            if not rows or rows[0] != checksum or rows[1:] != names[:len(rows) - 1]:
                sys.exit("Wrong files or nonconsecutive checkpoint. Use a fresh path.")
            done = len(rows) - 1
        else:
            with path.open("x", encoding="ascii") as f:
                print(checksum, file=f)
    if done:
        print(f"Trusting {done - 1} local results. Repeating {jobs[done - 1][0]}.")
    for i in range(max(done - 1, 0), len(jobs)):
        key, action = jobs[i]
        action()
        sys.stdout.flush()
        if path is not None and i >= done:
            with path.open("a", encoding="ascii") as f:
                print(key, file=f)
    print("All 25 checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--state", type=Path, help="optional trusted local progress file")
    replay(parser.parse_args().state)
