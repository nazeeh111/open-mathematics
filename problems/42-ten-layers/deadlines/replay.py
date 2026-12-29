"""Recompute the finite parts of the selection and merger proofs.

From the parent directory, run python3 -B deadlines/replay.py.
A local --state file records complete tasks. Earlier entries are trusted
on resumption and the last completed task is repeated.
"""
import argparse
from collections import Counter
from contextlib import ExitStack, redirect_stdout
from hashlib import sha256
from io import StringIO
from itertools import permutations
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import openings
import witnesses
from openings import FIRST, SPARSE, TWO, require

HERE = Path(__file__).resolve().parent
NETWORKS = HERE.parent / "networks"
CXX = os.environ.get("CXX", "c++")
SOURCES = ("expression", "sumcheck", "reuse", "closure", "layers", "stages")
FILES = ("replay.py", "witnesses.py", "openings.py", "selector.txt", "six.txt",
         "seventeen.txt", "one.txt", "two.txt", "cuts.txt", "examples.txt")
REFS = ("3", "4", "5", "7", "8", "9", "10", "pairwise18", "three-first")


def fingerprint(mode):
    names = list(FILES) + [s+".cpp" for s in SOURCES]
    names += ["../networks/"+s+".txt" for s in REFS]
    h = sha256()
    for name in names:
        h.update(name.encode("ascii") + b"\0")
        h.update(sha256((HERE/name).read_bytes()).digest())
    return [1, mode, h.hexdigest()]


class Progress:
    def __init__(self, path, mode, jobs):
        self.path, self.done, self.index = path, 0, 0
        self.jobs = jobs
        if path is None:
            return
        tag = fingerprint(mode)
        if path.exists():
            lines = path.read_text(encoding="ascii").splitlines()
            require(lines and json.loads(lines[0]) == tag, "wrong replay checkpoint")
            require(path.read_bytes().endswith(b"\n"), "truncated checkpoint")
            self.done = len(lines)-1
            require(jobs[:self.done] == lines[1:], "bad checkpoint sequence")
            print("Using trusted local progress. Repeating the last completed task.")
        else:
            with path.open("x", encoding="ascii") as out:
                print(json.dumps(tag), file=out)

    def run(self, key, verify):
        require(key == self.jobs[self.index], "out of order")
        self.index += 1
        if self.index < self.done:
            return
        print(f"[{self.index}/{len(self.jobs)}] {key}", flush=True)
        verify(key)
        if self.path and self.index > self.done:
            with self.path.open("a", encoding="ascii") as out:
                print(key, file=out)


class Build:
    def __init__(self, cleanup):
        self.targets = {}
        self.cleanup = cleanup

    def run(self, name, *args, data=""):
        require(name in SOURCES, "unknown source")
        if name not in self.targets:
            fd, exe = tempfile.mkstemp(prefix="median-"+name+"-")
            os.close(fd)
            self.cleanup.callback(Path(exe).unlink, missing_ok=True)
            subprocess.run([CXX, "-O3", "-std=c++17", HERE/(name+".cpp"),
                            "-o", exe], check=True)
            self.targets[name] = exe
        text = subprocess.run([self.targets[name], *args], input=data, check=True,
                              stdout=subprocess.PIPE, encoding="ascii").stdout
        return text.splitlines()


def lines(file):
    return (HERE/file).read_text(encoding="ascii").splitlines()


def record(fn, *args):
    data = StringIO()
    with redirect_stdout(data):
        fn(*args)
    return data.getvalue().splitlines()


def first_masks(source):
    """Check orbit sizes and the exact minimum for every labelled set."""
    cases, holes = {}, {}
    for row in source:
        if row.startswith("case "):
            mask, weight, hits, size, count, best = map(int, row.split()[1:])
            require(mask.bit_count() == weight and count > 0 and best > 0,
                    "invalid residual record")
            require(mask not in cases, "duplicate orbit")
            cases[mask] = (hits, size, best)
        if row.startswith("hole "):
            mask, best = map(int, row.split()[1:])
            require(mask not in holes, "duplicate error set")
            holes[mask] = best

    words = [x for x in reversed(range(512)) if x.bit_count() == 4 and
             not (x & ~(x >> 1) & 85)]
    require(len(words) == 35 and len(cases) == 26, "wrong slice size")
    derived = {}
    for rep, (_, size, best) in cases.items():
        orbit = set()
        for perm in permutations(range(4)):
            index = []
            for w in words:
                v = (w & 256) | sum(((w >> (2*i)) & 3) << (2*j)
                                    for i, j in enumerate(perm))
                index.append(words.index(v))
            orbit.add(sum(1 << j for i, j in enumerate(index) if rep >> i & 1))
        require(min(orbit) == rep and len(orbit) == size, "orbit mismatch")
        for m in orbit:
            require(m not in derived, "two representatives for one orbit")
            derived[m] = best
    require(sum(s[0] for s in cases.values()) == 54, "wrong pair count")
    require(derived == holes and len(holes) == 362 and min(holes.values()) == 4,
            "incomplete labelled list")
    require(Counter(k.bit_count() for k in holes) == {16: 24, 17: 338},
            "error sizes")
    return [s for s in source if s.startswith("hole ")]


def validate_prefix():
    witnesses.selectors()
    net = witnesses.read(NETWORKS/"three-first.txt", 9)
    return "".join(openings.encode((i-1, j-1) for i, j in row)+"\n"
                   for row in net)


def build_tasks(mode):
    jobs = ["examples", "small"]
    if mode == "examples":
        return jobs
    jobs.extend(["one", "formula"])
    jobs.extend(f"two {key} {op}" for key, op in
                [(SPARSE[0], "and"), (SPARSE[0], "or"), (SPARSE[1], "and")])
    jobs.extend("cut "+p for p in TWO)
    if mode == "all":
        jobs.append("dual")
        jobs.extend(f"closure {key} {op}" for key in SPARSE for op in ("and", "or"))
        jobs.extend("audit "+p for p in TWO)
    return jobs


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--mode", choices=["all", "primary", "examples"], default="all")
    cli.add_argument("--state", type=Path, help="local checkpoint for a long run")
    args = cli.parse_args()
    require(sys.version_info >= (3, 10), "use Python 3.10 or later")
    jobs = build_tasks(args.mode)
    progress = Progress(args.state, args.mode, jobs)
    examples = lines("examples.txt")
    cases, dual = lines("cuts.txt"), lines("two.txt")
    masks = first_masks(lines("one.txt"))
    require([s.split()[1] for s in cases if s.startswith("case ")] ==
            [FIRST[1]+p for p in TWO], "missing sparse case")

    def check(key):
        kind, *parts = key.split()
        if kind == "examples":
            out = record(witnesses.main) + record(openings.basic)
            out.extend(record(openings.classify_survivors, cases))
            require(out == examples, "example, coverage or embedding error")
            print("Verified all constructions through 20 wires and all 19 embeddings.")
        elif kind == "small":
            got = build.run("layers", "small", data=validate_prefix())
            require(got == [s for s in dual if s.startswith(("rank ", "positive "))],
                    "small rank or positive control mismatch")
        elif kind == "one":
            require(build.run("expression") == lines("one.txt"), "one-layer trace")
            print("Verified 26 orbits and all 362 error sets.")
        elif kind == "dual":
            got = build.run("sumcheck")
            require([s for s in got if s.startswith("hole ")] == masks and
                    got[-1] == "checked every residual", "dual trace")
            print("Independent agreement on every minimum.")
        elif kind == "formula":
            head = FIRST[1]+TWO[1]
            out = build.run("reuse", head, "and")
            require(len(out) == 3 and out[-1].startswith("hit "), "missing control")
            openings.check_witness(head, out[-1].split()[1], 5)
        elif kind in ("two", "closure"):
            code, op = FIRST[0]+parts[0], parts[1]
            tag = f"{kind} {code} {op} "
            pattern = [s[len(tag):] for s in dual if s.startswith(tag)]
            require(pattern, "missing transcript")
            tool = "reuse" if kind == "two" else "closure"
            require(build.run(tool, code, op) == pattern, "wrong five-level result")
        elif kind in ("cut", "audit"):
            code = FIRST[1]+parts[0]
            tool = "layers" if kind == "cut" else "stages"
            def prefix(s):
                terms = s.split()
                return terms[2 if terms[0] == 'survivor' else 1][:18]
            expected = sorted(s for s in cases if prefix(s) == code)
            require(sorted(build.run(tool, code)) == expected, "changed case trace")
        else:
            raise ValueError("unknown step")

    with ExitStack() as cleanup:
        build = Build(cleanup)
        for key in jobs:
            progress.run(key, check)
    require(progress.index == len(jobs), "incomplete verification")
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
