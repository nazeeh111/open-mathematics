#!/usr/bin/env python3
"""Exhaustive upper witnesses for covered fourth layers on the two cubes.

With no argument, check the whole list. With a one-based row number,
write that entire network in the input format of check.py.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True

from check import parse_rows
from covers import ANCHORS
from projections import free, matchings, require, sorts
from transfer import network


def openings():
    # Place the extra sorted pair at the endpoints, as in extension.txt.
    fixed = tuple((i+1, j+1) for i, j in ANCHORS)
    for row in matchings(free(fixed, 18)):
        yield tuple(sorted(fixed + row))


def rows():
    path = Path(__file__).resolve().parent / "networks/completions.txt"
    stem = network("extension", 18, 11)[:3]
    for line in path.read_text(encoding="ascii").splitlines():
        tail = parse_rows(line.split("|"), 18, 8)
        yield stem + tuple(tuple(sorted(row)) for row in tail)


def audit():
    seen = set()
    for net in rows():
        require(sorts(18, net), f"bad completion {len(seen)+1}")
        require(net[3] not in seen, "duplicate opening")
        seen.add(net[3])
    wanted = set(openings())
    # When present, a second comparison of the two outer wires fixes them.
    normalized = {tuple(e for e in m if e != (0, 17)) for m in wanted}
    require(len(wanted) == 764 and len(normalized) == 688, "unexpected coverage")
    require(seen == normalized, "missing or unexpected upper witness")
    print(f"All {len(seen)} witnesses sort all 262144 inputs, "
          f"covering {len(wanted)} fourth layers including repeats", flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        audit()
    else:
        k = int(sys.argv[1])
        for i, net in enumerate(rows(), 1):
            if i == k:
                for row in net:
                    print(" ".join(f"{a+1},{b+1}" for a, b in row))
                break
        else:
            sys.exit("no such one-based row")
