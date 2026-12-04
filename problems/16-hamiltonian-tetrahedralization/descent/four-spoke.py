"""Verify opposite u-side ports after each admissible four-spoke repair."""
from itertools import combinations
from pathlib import Path
from runpy import run_path
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
geometry = run_path(str(root / "two-plane-join.py"))
verify, det = geometry["verify"], geometry["det"]
u, a = 4, 5


def cell(*labels):
    return frozenset(labels)


def star():
    return [cell(u, a, j, (j+1) % 4) for j in range(4)]


def port(i):
    return cell(u, i, (i+1) % 4)


def replacement(mode, i):
    left, right = (i-1) % 4, (i+1) % 4
    if mode == "axial":
        opposite = (i+2) % 4
        return [cell(i, opposite, pole, side)
                for pole in (u, a) for side in (left, right)]
    shared = (u, a, i)
    kept = [t for t in star() if i not in t]
    patches = [cell(left, right, x, y) for x, y in combinations(shared, 2)]
    if mode == "flat":
        patches = [t for t in patches if u in t]
    return kept + patches


def port_path(cells, entry, exit_face):
    def extend(path):
        if len(path) == len(cells):
            return path if exit_face <= path[-1] else None
        for t in cells:
            if t not in path and (len(t & path[-1]) == 3 if path else entry <= t):
                result = extend(path + [t])
                if result:
                    return result
        return None
    return extend([])


def coordinates(mode, i):
    if mode == "axial":
        rim = [(2,0,1), (0,2,1), (-2,0,1), (0,-2,1)]
    else:
        rim = [(2,0,2 if mode == "flat" else 1), (1,2,1),
               (-2,0,1), (1,-2,1)]
    points = [rim[(j-i) % 4] for j in range(4)]
    return points + [(0,0,5), (0,0,0)]


def check():
    total = 0
    for mode in ("strict", "flat", "axial"):
        for i in range(2 if mode == "axial" else 4):
            points = coordinates(mode, i)
            verify(points, star())
            cells = replacement(mode, i)
            assert len(cells) == (5 if mode == "strict" else 4)
            for j in range(2):
                entry, exit_face = port(j), port(j+2)
                assert not port_path(star(), entry, exit_face)
                answer = port_path(cells, entry, exit_face)
                assert answer
                verify(points, answer)
                total += 1
    print(f"10 repairs, {total} opposite-port pairs; exact circuits and volumes verified")


def locked_block():
    names = "cab0123u"
    def vertices(s):
        return frozenset(names.index(v) for v in s)
    xy = [(0,0), (1,0), (0,1), (-1,-1), (2,0), (-1,2), (-2,0)]
    heights = [0, 0, 0, 2, 1, 1, 3]
    points = [tuple(12*t//(1+h) for t in (*p, 1)) for p, h in zip(xy, heights)]
    points.append((0, 0, 0))
    bases = "cab ca0 a01 ab1 b12 bc2 c23".split()
    expected = bases + "c03 01u 12u 23u 30u".split()
    assert set(geometry["supports"](points)) == set(map(vertices, expected))
    old = [vertices("u"+s) for s in bases]
    entry, leave = vertices("uc0"), vertices("uc3")
    assert not port_path(old, entry, leave)
    candidates = strict_moves = 0
    for x, y in combinations(old, 2):
        shared = x & y
        if len(shared) != 3:
            continue
        axis = x ^ y
        labels = sorted(x | y)
        coeff = [(-1)**i * det(*(points[v] for v in labels[:i]+labels[i+1:]))
                 for i in range(5)]
        positive = {v for v, z in zip(labels, coeff) if z > 0}
        strict = all(coeff) and positive in (axis, shared)
        patched = [t for t in old if t not in (x, y)]
        patched.extend(axis | (shared - {v}) for v in shared)
        fits = bool(port_path(patched, entry, leave))
        assert not (fits and strict)
        candidates += fits
        strict_moves += bool(strict)
    assert (candidates, strict_moves) == (7, 1)
    # The diagonal c1 crosses ua. Replace the four cells in this star.
    cells = [t for t in old if names.index("a") not in t]
    cells.extend(vertices("c1"+pole+side) for pole in "ua" for side in "0b")
    path = port_path(cells, entry, leave)
    assert path
    verify(points, [vertices("uc03"), *path])
    print("8-vertex simplicial block: 7 single-flip candidates blocked; 4→4 path verified")


if __name__ == "__main__":
    check()
    locked_block()
