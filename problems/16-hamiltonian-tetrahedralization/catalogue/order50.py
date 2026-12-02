"""Replay the order-50 cut proof using the indicated native checker directory."""
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from subprocess import check_output, run
from tempfile import TemporaryDirectory
import sys

from verify import COUNTS, HERE, check

A_EDGES = run_path(str(HERE / "four-contacts.py"))["CATALOGUE"] | {
    36: (1266106, "aa2401699ab0b00127f34ca9836b1cfd5a15c7ee6a99a58dd1da50c6eee736bd")
}


MARKED = {
    "a": {16:6, 18:4, 20:16, 22:54, 24:270, 26:1324, 28:6904},
    "b": {24:4, 26:24, 28:98, 30:556, 32:3104, 34:18038, 36:103706},
}


def pinned(path, order, count, digest):
    header = b">>planar_code<<"
    data = path.read_bytes()
    check(data.startswith(header) and len(data) == len(header)+count*(4*order+1)
          and sha256(data).hexdigest() == digest, f"unexpected catalogue {path.name}")


def unique(nonham, tools):
    hashes = {name:digest for digest,name in
              (r.split() for r in (HERE / "inputs.sha256").read_text().splitlines())}
    for order,expected in ((38,6),(40,24),(42,150),(44,624)):
        name = f"nonham{order}m4.pc"
        path = nonham / name
        pinned(path, order, COUNTS[order], hashes[name])
        rows = [list(map(int, line.split())) for line in
                check_output([tools / "order50-unique", path], text=True).splitlines()]
        check(len(rows) == expected and all(n == 1 for _,n in rows)
              and all(1 <= i <= COUNTS[order] for i,_ in rows)
              and [i for i,_ in rows] == sorted({i for i,_ in rows}),
              "seven-edge augmentation failed uniqueness or count check")
        print(f"non-Hamiltonian {order}: {expected} seven-edge sets, each unique", flush=True)


def cap_bounds(aedge, tools, work):
    for kind,orders in (("a",range(16,29,2)), ("b",range(24,37,2))):
        for order in orders:
            path = aedge / f"planarcubic_aedge_{order}.pc"
            count,digest = A_EDGES[order]
            pinned(path, order, count, digest)
            caps = work / f"{kind}{order}.txt"
            with caps.open("wb") as output:
                run([tools / "order50-caps", path, kind], stdout=output, check=True)
            marks = [tuple(map(int, r.split())) for r in caps.read_text().splitlines()]
            check(len(marks) == MARKED[kind][order] and marks == sorted(set(marks)) and all(1<=i<=count and 0<=v<order
                  for i,v in marks), "invalid marked records")
            check(not check_output([tools / "order50-resources", path, caps, kind]),
                  "feasible joint projection found")
            print(f"{kind}-edge {order}: {len(marks)} marked caps passed", flush=True)


if __name__ == "__main__":
    nonham, aedge, tools = (Path(s).resolve() for s in sys.argv[1:])
    with TemporaryDirectory(prefix=".order50-", dir=Path.cwd()) as work:
        unique(nonham, tools)
        cap_bounds(aedge, tools, Path(work))
