"""One degree-five interior Steiner point uses all six ports of its star.

The seed is the triangular bipyramid on labels 0 through 4. Tips 5, 6,
and 7 lie beyond the two incident seed facets at edges 01, 23 and 24,
respectively. This leaves three separate two-cell exterior intervals on
the supplied cycle. Removing label 8 fills the cavity by the two cells
0123 and 0124.
"""

from itertools import pairwise
from pathlib import Path
from runpy import run_path

geometry = run_path(str(Path(__file__).with_name("two-steiner.py")))
points = [
    (0, 0, 0), (60000, 0, 0), (0, 60000, 0),
    (10000, 10000, 60000), (13000, 17000, -60000),
    (30127, -167, -8), (4886, 35181, 30307), (6393, 38716, -30300),
    (13001, 14007, 113),
]
cycle = geometry["cells"](*"1238 0138 0135 0145 0148 1248 1247 0247 0248 0238 0236 1236".split())
path = geometry["cells"](*"0236 1236 0123 0135 0145 0124 1247 0247".split())


def main():
    old, new = set(cycle), set(path)
    boundary = set(geometry["facets"](points[:-1]))
    assert set(geometry["facets"](points)) == boundary
    assert set().union(*boundary) == set(range(8))  # all but 8 are extreme
    geometry["check_tiling"](points, old, boundary)
    geometry["check_tiling"](points[:-1], new, boundary)
    geometry["check_order"](old, cycle, close=True)
    geometry["check_order"](new, path)
    retained = {t for t in old if 8 not in t}
    assert len(retained) == 6 and retained <= new
    assert new - retained == set(geometry["cells"]("0123", "0124"))
    assert set().union(*(t - {8} for t in old - retained)) == set(range(5))
    ports = {a & b for a, b in pairwise(cycle + [cycle[0]]) if (8 in a) != (8 in b)}
    assert len(ports) == 6 and all(len(f) == 3 for f in ports)
    print("12-cell cycle with six ports and three exterior intervals; "
          "8-cell vertex-only path retains all six exterior tetrahedra.")


if __name__ == "__main__":
    main()
