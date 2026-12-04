"""All tetrahedralizations of a seven-vertex hull and both sides of its alignment."""
from itertools import combinations
from pathlib import Path
from runpy import run_path
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
enum = run_path(str(root / "obstruction/enumerate.py"))
supports = run_path(str(root / "two-plane-join.py"))["supports"]
u, a = 5, 6
rim = [(-798, 0, 399), (1026, 342, 171), (798, 0, 399),
       (798, -532, 266), (756, -756, 126)]
outside = {frozenset((1, 2, 3, u)), frozenset((1, 3, 4, u))}
ports = [frozenset((u, 1, 2)), frozenset((u, 3, 4))]
facets = ({frozenset((a, i, (i+1) % 5)) for i in range(5)} |
          {frozenset(s) for s in [(u,0,1), (u,0,4), (u,1,4), (1,2,3), (1,3,4)]})


def signs(points):
    return [enum["orient"](*(points[i] for i in tet))
            for tet in combinations(range(7), 4)]


def route(cells):
    def extend(last, remaining):
        if ports[1] <= last:
            return not remaining
        return any(extend(t, remaining - {t}) for t in remaining if len(last & t) == 3)
    return any(extend(t, cells - {t}) for t in cells if ports[0] <= t)


def exhaustive(offset):
    pts = rim + [(0, 0, 0), (0, offset, 1197)]
    assert set(map(frozenset, supports(pts))) == facets
    tets, compatible, interior, incidence = enum["complex_data"](pts)
    whole = list(enum["triangulations"](compatible, interior, incidence))
    assert len(whole) == len(set(whole))
    assert all(enum["path_in_dual"]([tets[i] for i in mesh]) is not None for mesh in whole)
    local = []
    for mesh in whole:
        cells = {frozenset(tets[i]) for i in mesh}
        if outside <= cells:
            local.append(cells - outside)
    result = len(whole), len(local), sum(map(route, local))
    print(f"a_y={offset}: {result[0]} whole meshes, all Hamiltonian; "
          f"{result[1]} fixed-exterior meshes, {result[2]} local port paths")
    return result, signs(pts)


def check():
    minus, left = exhaustive(-1)
    zero, center = exhaustive(0)
    plus, right = exhaustive(1)
    assert (minus, zero, plus) == ((26,5,1), (21,3,0), (25,4,1))
    flat = [tet for tet, det in zip(combinations(range(7), 4), center) if det == 0]
    assert flat == [(0,2,u,a)]
    for l,c,r in zip(left, center, right):
        assert 2*c == l+r
        assert l*r < 0 if c == 0 else l*c > 0 and r*c > 0


if __name__ == "__main__":
    check()
