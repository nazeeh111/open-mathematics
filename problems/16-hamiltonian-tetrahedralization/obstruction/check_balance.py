"""Replay free-end, constrained, and cell-count tests for the joint solver."""
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
from runpy import run_path

from balance import solve
from enumerate import complex_data, triangulations

HERE = Path(__file__).resolve().parent


def compare(points, **options):
    result = solve(points, **options)
    assert result["status"] == "sat", result
    path = list(map(tuple, result["path"]))
    assert len(set(path)) == len(path) and all(len(set(a) & set(b)) == 3
                                               for a,b in zip(path,path[1:]))
    cells, compatible, interior, owners = complex_data(points)
    goal = {cells.index(c) for c in path}
    assert any(set(mesh) == goal for mesh in triangulations(compatible, interior, owners))
    return len(path)


def main():
    cube = list(product((0,1), repeat=3))
    compare(cube)
    compare([tuple(Fraction(x,7) for x in p) for p in cube])
    compare(json.loads((HERE/'prism.json').read_text()))
    octa = [tuple(sign*(i==j) for i in range(3)) for j in range(3) for sign in (-1,1)]
    compare(octa)
    assert solve(octa,start=(0,2,4),finish=(1,3,5))["status"] == "unsat"
    # A tetrahedron may use its single cell as both endpoints.
    assert compare([(0,0,0),(1,0,0),(0,1,0),(0,0,1)],start=(0,1,2),finish=(1,2,3)) == 1
    base = [(1,1,1),(-1,-1,1),(-1,1,-1),(1,-1,-1)]
    capped = [tuple(scale*x for x in p) for scale in (3,-2) for p in base]
    assert solve(capped,max_cells=6)["status"] == "unsat"
    assert compare(capped,max_cells=7) == 7
    fixture = run_path(str(HERE.parent/'descent/search/check.py'))
    points = fixture['POINTS']
    assert solve(points,max_cells=12)["status"] == "unsat"
    result = solve(points,max_cells=13)
    assert result["status"] == "sat" and len(result["path"]) == 13
    from collections import Counter
    from itertools import combinations
    initial = fixture['initial_mesh']()
    faces = Counter(f for cell in initial for f in combinations(sorted(cell),3))
    boundary = [f for f,count in faces.items() if count==1]
    verify = run_path(str(HERE.parent/'hard-search/verify.py'))['check']
    print(verify(points,boundary,result["path"]))
    print("Verified bounded minima of 7 and 13, and free-end and prescribed-contact controls.")


if __name__ == "__main__":
    main()
