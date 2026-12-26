"""An insertion using a square twice, with one flat and one strict exchange."""
import json
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ladders"))
from examples import coordinates, det

if not __debug__:
    raise RuntimeError("Use an interpreter with assertions enabled")


def stack(points, side, opposite, facets):
    # Approach a point in the relative interior of side from outside.
    weights = [sum(points[i][j] for i in side) for j in range(4)]
    for n in range(512):
        row = [(x << n) - y for x, y in zip(weights, points[opposite])]
        if row[3] <= 0:
            continue
        divisor = gcd(*row)
        row = tuple(x // divisor for x in row)
        extended = points + [row]
        ok = True
        for t in facets:
            if set(t) == set(side):
                continue
            sign = next(det(points, *t, i) for i in range(len(points)) if det(points, *t, i))
            if det(extended, *t, len(points)) * sign <= 0:
                ok = False
                break
        if ok:
            points.append(row)
            return
    raise ValueError("stacking failed")


def construct():
    # Remove site k in the unique order-13 record with one center.
    # Relabel l and m as 10 and 11. The hole in the outer disk has
    # corners 3,9,10,4. The larger triangular section is 12,13,14.
    inner = [
        [0, 1, 2], [0, 2, 3], [0, 3, 4], [0, 4, 5], [0, 5, 1], [1, 5, 6],
        [1, 6, 7], [1, 7, 2], [2, 7, 8], [2, 8, 3], [3, 8, 9], [4, 10, 5],
        [5, 10, 6], [6, 10, 11], [6, 11, 7], [7, 11, 8], [8, 11, 9], [9, 11, 10],
    ]
    band = [
        [3, 12, 13], [3, 9, 13], [9, 13, 14], [9, 10, 14],
        [10, 14, 12], [10, 4, 12], [4, 3, 12],
    ]
    outer = [12, 13, 14]
    base = inner + band
    points = coordinates(base, outer, {0, 2})
    sides = [[12, 13, 15], [13, 14, 15], [14, 12, 15]]
    stack(points, sides[0], 14, base + sides)
    above = [[x, y, 16] for x, y in [(12, 13), (13, 15), (15, 12)]]
    stack(points, sides[2], 13, base + sides[1:] + above)
    host = [sides[0] + [16], outer + [15], sides[2] + [17]]
    # The order follows the mixed edges for red sites 0,2,3,6,10,11.
    # Omit faces 1 and 13. The complementary pairing in the disk
    # joins side 3 to 0 and side 1 to 2, with side numbers from zero.
    first = [2, 3, 4, 0, 7, 8, 9, 10]
    second = [17, 16, 15, 14, 6, 5, 12, 11]
    visits = []
    for route in (first, second):
        cells = []
        for i in route:
            if i == 0:
                cells += [[0, 1, 3, 15], [1, 2, 3, 15]]
            elif i == 17:
                cells += [[6, 9, 10, 15], [6, 9, 10, 11], [6, 9, 11, 15]]
            else:
                cells.append(inner[i] + [15])
        visits.append(cells)
    belt = [t + [15] for t in band]
    path = [host[0], belt[0], belt[6]] + visits[0] + [belt[1], belt[2], belt[3]]
    path += visits[1] + [belt[5], belt[4], host[2]]
    return dict(points=points, inner=inner, band=band, host=host, path=path)


if __name__ == "__main__":
    print(json.dumps(construct(), indent=2))
