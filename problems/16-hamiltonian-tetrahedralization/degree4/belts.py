"""Construct and certify common-apex paths in integer prismatoid chains."""
from pathlib import Path
from runpy import run_path
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
tools = run_path(str(root / "two-planes.py"))
facet_data, validate = tools["facet_data"], tools["validate"]
strip, perimeter, walk_cycle = tools["strip"], tools["perimeter"], tools["walk_cycle"]


def cycles(points, rings):
    sets, polygons, _, _ = facet_data(points)
    groups = []
    for low, high in zip(rings, rings[1:]):
        mixed = [f for f in sets if f <= low | high and f & low and f & high]
        groups.append(walk_cycle(mixed, lambda f, g: len(f & g) == 2))
    assert {f for group in groups for f in group} | {rings[0], rings[-1]} == set(sets)
    return groups, {f: poly for f, poly in zip(sets, polygons)}


def entry_path(cycle, low, high, entering):
    i, = (i for i,f in enumerate(cycle) if entering <= f)
    owner = cycle[i]
    if len(owner) == 4:
        # Split along a diagonal from the preceding lower corner to the
        # following upper corner. Travel around the other side of the belt.
        before = owner & cycle[i-1]
        after = owner & cycle[(i+1) % len(cycle)]
        lower = (owner & low) | (after & high)
        upper = (owner & high) | (before & low)
        assert len(lower & upper) == 2 and after <= lower and before <= upper
        return [lower] + cycle[i+1:] + cycle[:i] + [upper]
    for step in (-1, 1):
        last = cycle[(i-step) % len(cycle)]
        if len(last & high) == 2:
            return [cycle[(i+step*j) % len(cycle)] for j in range(len(cycle))]
    raise AssertionError("entry triangle has no upper-contact neighbor")


def first_paths(cycle, low, high):
    for apex in sorted(low):
        first, = (i for i,f in enumerate(cycle) if apex not in f and apex in cycle[i-1])
        path = []
        for f in cycle[first:] + cycle[:first]:
            if apex in f:
                break
            path.append(f)
        for order in (path, path[::-1]):
            if len(order[-1] & high) == 2:
                yield apex, order


def replay(rings_xyz, force_blocked_quad=False):
    points = [p for row in rings_xyz for p in row]
    rings = []
    start = 0
    for row in rings_xyz:
        rings.append(frozenset(range(start, start + len(row))))
        start += len(row)
    belts, polygons = cycles(points, rings)
    for apex, order in first_paths(belts[0], rings[0], rings[1]):
        blocked = 0
        for k, belt in enumerate(belts[1:], 1):
            low, high = rings[k:k+2]
            entering = order[-1] & low
            i, = (i for i,f in enumerate(belt) if entering <= f)
            blocked += (len(belt[i]) == 4 and
                        all(len(belt[(i+j) % len(belt)] & high) == 1 for j in (-1,1)))
            order = order + entry_path(belt, low, high, entering)
        if force_blocked_quad and blocked == 0:
            continue
        order = order + [rings[-1]]
        cells = []
        for i, f in enumerate(order):
            polygon = polygons[f] if f in polygons else sorted(f)
            sides = perimeter(polygon)
            entry = tuple(sorted(f & order[i-1])) if i else None
            exit_side = tuple(sorted(f & order[i+1])) if i+1 < len(order) else None
            if entry is None:
                entry = next(s for s in sides if s != exit_side)
            if exit_side is None:
                exit_side = next(s for s in sides if s != entry)
            assert entry in sides and exit_side in sides and entry != exit_side
            cells.extend((apex, *tri) for tri in strip(polygon, entry, exit_side))
        count = validate(list(polygons.values()), dict(apex=apex, tetrahedra=cells), points)
        return len(belts), len(points), count, blocked
    raise AssertionError("no requested first-belt exit")


if __name__ == "__main__":
    # A strict bulge at the middle rim makes all its edges true hull edges.
    # The incoming right side x=20 is owned by a quadrilateral whose
    # two lateral neighbors each contain just one upper vertex.
    triangle = [(1,1),(-1,0),(1,-1)]
    bulge = [[(x,y,0) for x,y in triangle],
             [(20*x,20*y,1) for x,y in triangle],
             [(x,4*y,2) for x,y in triangle]]
    print("bulged triangular rings", replay(bulge, True))
    # Clear denominators in the rational octahedral chain realization.
    rings = []
    height = 0
    for j in range(5):
        rings.append([((-1)**j * 4**(4-j)*x, (-1)**j * 4**(4-j)*y, height)
                      for x,y in [(1,0),(0,1),(-1,-1)]])
        height += 16**max(3-j,0)
    print("four octahedral belts", replay(rings))
