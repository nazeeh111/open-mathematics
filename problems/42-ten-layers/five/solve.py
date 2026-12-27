"""Append five layers or determine that no such ending exists."""

import argparse
import os
import subprocess
import sys
import tempfile
from contextlib import contextmanager
from itertools import pairwise
from pathlib import Path

from cases import decode, encode, require

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))


@contextmanager
def executable():
    # Do not need a persistent build directory or an installed solver.
    fd, name = tempfile.mkstemp(prefix="five-")
    os.close(fd)
    try:
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                str(HERE / "cover.cpp"),
                "-o",
                name,
            ],
            check=True,
        )
        yield name
    finally:
        Path(name).unlink(missing_ok=True)


def run(program, problems, solve, common=False):
    commands = []
    for n, prefix in problems:
        require(1 <= n <= 18, "expected between one and eighteen wires")
        fields = [str(n), str(len(prefix))] + [encode(row, n) for row in prefix]
        commands.append(" ".join(fields))
    require(not (common and solve), "ambiguous mode")
    args = [program] + (["--solve"] if solve else ["--common"] if common else [])
    out = subprocess.run(
        args,
        input="\n".join(commands) + "\n",
        check=True,
        capture_output=True,
        text=True,
    )
    reports = out.stdout.splitlines()
    require(len(reports) == len(commands), "incomplete native run")
    results = []
    for (n, prefix), text in zip(problems, reports):
        size, contexts, trace, why, where, *rest = text.split()
        counts = [int(x) for x in trace.split(",")]
        stats = [int(size), int(contexts), counts, why, int(where)]
        if solve:
            require(len(rest) >= 2 and rest[1] in ("no", "yes"), "result")
            if rest[1] == "yes":
                rows = rest[2:]
                require(len(rows) == 5 and all(len(x) == n for x in rows), "length")
                stats.append([decode(row) for row in rows])
            else:
                require(len(rest) == 2, "unexpected output")
                stats.append(None)
        else:
            require(not rest, "unexpected branch")
        results.append(stats)
    return results


def check_all(n, layers):
    """Directly run all words in parallel, one bit per input."""
    size = 1 << n
    full = (1 << size) - 1
    low = [((full // ((1 << (1 << i)) + 1)) << (1 << i)) for i in range(n)]
    for row in layers:
        require(decode(encode(row, n)) == tuple(sorted(row)), "malformed row")
        for i, j in row:
            low[i], low[j] = low[i] & low[j], low[i] | low[j]
    require(all(a & ~b == 0 for a, b in pairwise(low)), "unsorted output")


def main():
    from check import parse_rows

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("path", type=Path, help="one row per line, pairs like 1,4")
    parser.add_argument("--layers", type=int, help="read only this many initial lines")
    args = parser.parse_args()
    require(1 <= args.n <= 18, "unsupported width")
    lines = args.path.read_text(encoding="ascii").splitlines()
    t = len(lines) if args.layers is None else args.layers
    require(0 <= t <= len(lines), "invalid prefix length")
    prefix = parse_rows(lines[:t], args.n, t)
    with executable() as program:
        (stats,) = run(program, [(args.n, prefix)], True)
    ending = stats[-1]
    if ending is None:
        print("No five-layer completion for this prefix.", file=sys.stderr)
        return 1
    layers = prefix + ending
    check_all(args.n, layers)
    for row in layers:
        print(" ".join(f"{a + 1},{b + 1}" for a, b in row))
    return 0


if __name__ == "__main__":
    sys.exit(main())
