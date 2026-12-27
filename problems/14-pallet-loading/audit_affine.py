"""Independent replay of the affine certificates in the Lean sources.

Read the literal H, V and S lists, not the Python marker schedules.
The S entries are filled by the cyclic arrays of pallet.tex, Section 9.
We expand their bounded numbers of grids only. No loop scales with z.
"""
from pathlib import Path
import re

from audit_turns import check
from cyclic import Array, Grid, verify_array
from multiples import bounds, verify


def records(moves, a):
    module = {5: "FiveMoves", 7: "SevenMoves", "pair": "PairedExamples"}[moves]
    source = Path(__file__).with_name("lean").joinpath(module+".lean").read_text()
    body = re.search(rf"def series{a} : List Entry :=\s*\[(.*?)\]", source, re.S)[1]
    for item in body.splitlines():
        name, x, y, c, r = item.strip().rstrip(",").split()

        def pair(raw):
            assert re.fullmatch(r"\(\d+,\d+\)", raw)
            return tuple(map(int, raw[1:-1].split(",")))

        assert name in (".H", ".V", ".S")
        cols = pair(c) if name == ".V" else (int(c), 0)
        rows = pair(r) if name == ".H" else (int(r), 0)
        yield name[1], pair(x), pair(y), cols, rows


def grids(entries, a, d0, z):
    d = d0+z
    b = d*a+1
    for kind, *fields in entries:
        x, y, c, r = (p+z*q for p, q in fields)
        if kind == "H":
            yield Grid(x, y, b, a, c, r)
        elif kind == "V":
            yield Grid(x, y, a, b, c, r)
        else:
            array = Array(r, 1, b, d*a, b, d*a)
            count = d*(r+1)**2
            assert verify_array(array.width, array.height, a, b, count, array)
            assert not verify_array(array.width, array.height, a, b, count+1, array)
            for k in range(c):
                for i in range(r+1):
                    for j in range(r+1):
                        g = array.grid_at(i, j, a, b)
                        yield Grid(x+k*array.width+g.x, y+g.y, g.w, g.h,
                                   g.columns, g.rows)


def audit():
    for a, d0, q, r, base, slope in (
            (34, 5, 61, 199, 61052, 12139),
            (39, 5, 70, 229, 80561, 16030),
            (20, 6, 37, 153, 34249, 5661),
            (27, 6, 50, 209, 63087, 10450),
            (34, 6, 63, 265, 100661, 16695),
            (41, 6, 76, 321, 146971, 24396),
            (44, 10, 79, 259, 205075, 20461),
            (47, 11, 86, 323, 306149, 27778)):
        module, label, expected = {
            5: (5, a, (37, 5)), 6: (7, a, (54, 6)),
            10: ("pair", 5, (80, 10)), 11: ("pair", 6, (74, 10))
        }[d0]
        entries = list(records(module, label))
        assert (len(entries), sum(row[0] == "S" for row in entries)) == expected
        for z in (0, 1, 43, 2**1024+1):
            b, n = (d0+z)*a+1, base+slope*z
            assert q*r*b == a*n+1
            args = 7*q*b+5, 7*r*b+3, 7*a, 7*b
            check(*args, n, grids(entries, a, d0, z))
            high, plan = bounds(*args)
            assert high == plan.count == n and verify(*args, n, plan)
            assert not verify(*args, n+1, plan)
        print("short", a, "minimum d", d0, "entries", len(entries),
              "base", base, "slope", slope, flush=True)


if __name__ == "__main__":
    audit()
