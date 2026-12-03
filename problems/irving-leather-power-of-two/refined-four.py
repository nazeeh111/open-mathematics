"""Intersect balanced-cut bounds with a first-event and triple-cost bound."""
import argparse
from functools import cache
from pathlib import Path
import runpy
import subprocess

here = Path(__file__).resolve().parent
balanced = runpy.run_path(str(here / "balanced-four.py"))
cross = runpy.run_path(str(here / "cross-cells.py"))
frontier_path = here / "six-cost-grid.txt"
use_flow = False


@cache
def raw_inputs():
    variants = cross["build"]()
    payload = "\n".join(" ".join(map(str, raw)) for raw, *_ in variants)
    return variants, payload


def condition(f, rows):
    variants, payload = raw_inputs()
    triple = min(38, balanced["initial"](6, max(0, 24 - 4 * f)))
    data = "\n".join(" ".join(map(str, r)) for r in rows) + "\n" + payload
    six_table = here / (f"six-flow-{f}.txt" if use_flow and f else "six-exact.txt")
    output = subprocess.run(
        [here / "missing-budget-first.local", str(triple), six_table, frontier_path, "first"],
        input=data, text=True, check=True, capture_output=True,
    ).stdout.splitlines()
    tables = [{} for _ in range(49 - 8 * f)]
    for (_, counts, cost, pattern), line in zip(variants, output, strict=True):
        scores = list(map(int, line.split()))
        assert len(scores) == 49 - cost
        keys = cross["joint_orbit"](counts, pattern)
        for extra, score in enumerate(scores[:max(0, len(tables) - cost)]):
            table = tables[cost + extra]
            for key in keys:
                table[key] = max(score, table.get(key, -1))
    return tables


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frontier", nargs="?", default="six-cost-grid.txt")
    parser.add_argument("width", nargs="?", type=int, choices=[252, 268], default=268)
    parser.add_argument("--flow", action="store_true")
    args = parser.parse_args()
    frontier_path = here / args.frontier
    use_flow = args.flow
    balanced["width"][:] = [min(value, args.width) for value in balanced["width"]]
    balanced["run"](condition)
