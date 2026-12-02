"""Realize a nonbinary cactus of four edge stars and a triangular bridge."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, pairwise
import json
from math import lcm
from pathlib import Path
from runpy import run_path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'specialization'))
from extension_hull import Extension, mean, validate_facets

witness = run_path(str(HERE/'tree-ports.py'))['witness']
verify = run_path(str(HERE.parent/'hard-search/verify.py'))['check']
oracle = run_path(str(HERE.parent/'obstruction/enumerate.py'))
signs_oracle = run_path(str(HERE.parent/'specialization/irrational/decision.py'))


def build():
    # First empty sector supplies the bridge. The three descendent cycles
    # have lengths four, three and five, so not all intersections are triangles.
    tree = [[], [[], [], []], [], [[], []], [[], [], [], []]]
    boundary_cycle = list(map(frozenset, witness(tree)))
    points = [(0,0,3),(0,0,-3),(2,0,0),(1,2,0),(-1,2,0),(-2,0,0),(0,-2,0)]
    points = [tuple(map(Fraction,p)) for p in points]
    ring = [2,3,4,5,6,2]
    base = [(p,x,y) for x,y in pairwise(ring) for p in (0,1)]
    state = Extension(points, base, Fraction(1,128))
    cells = {frozenset((0,1,x,y)) for x,y in pairwise(ring)}

    def stack_edge(x, y, p, q):
        return state.insert(mean([state.points[x],state.points[y]]), [(p,x,y),(q,x,y)])

    def attach(children, p, q, x, y):
        if not children:
            return
        z = stack_edge(x,y,p,q)
        cells.update([frozenset((p,x,y,z)),frozenset((q,x,y,z))])
        chain = [p,z]
        for _ in children[2:]:
            after = stack_edge(z,q,x,y)
            # Placing adds two cones over xzq and yzq. Reverse the three-cell
            # star about zq; the net replacement splits one sector of xy.
            cells.remove(frozenset((x,y,z,q)))
            cells.update([frozenset((x,y,z,after)),frozenset((x,y,after,q))])
            chain.append(after)
            z = after
        chain.append(q)
        for sub,(a,b) in zip(children,pairwise(chain)):
            attach(sub,x,y,a,b)

    for sub,(x,y) in zip(tree,pairwise(ring)):
        attach(sub,0,1,x,y)

    assert set(boundary_cycle) == {frozenset(f) for f in state.facets}
    cap = frozenset((0,2,3))
    pos = boundary_cycle.index(cap)
    before, after = boundary_cycle[pos-1], boundary_cycle[(pos+1)%len(boundary_cycle)]
    z = state.insert(mean([state.points[i] for i in cap]), [cap])
    cells.add(cap | {z})
    new = [frozenset((*pair,z)) for pair in combinations(sorted(cap),2)]
    first, = [f for f in new if (cap & before) <= f]
    last, = [f for f in new if (cap & after) <= f]
    middle, = set(new)-{first,last}
    cycle = boundary_cycle[:pos] + [first,middle,last] + boundary_cycle[pos+1:]
    assert set(cycle) == {frozenset(f) for f in state.facets} and len(set(cycle)) == len(cycle)
    assert all(len(f & g) == 2 for f,g in pairwise(cycle+cycle[:1]))
    validate_facets(state.points,list(state.facets.values()),state.planes)
    denominator = lcm(*(x.denominator for p in state.points for x in p))
    points = [tuple(int(x*denominator) for x in p) for p in state.points]
    faces = Counter(f for t in cells for f in combinations(sorted(t),3))
    assert all(count == (1 if f in state.facets else 2) for f,count in faces.items())
    assert {f for f,count in faces.items() if count == 1} == set(state.facets)
    edges = {e for t in cells for e in combinations(sorted(t), 2)}
    exterior = {e for f in state.facets for e in combinations(f, 2)}
    interior = edges - exterior
    lengths = sorted(sum(set(e) <= t for t in cells) for e in interior)
    assert lengths == [3,4,5,5]
    edge_counts = {f: len(set(combinations(f,2)) & interior) for f in faces}
    assert max(edge_counts.values()) == 1
    bridges = sum(k == 2 and edge_counts[f] == 0 for f,k in faces.items())
    assert bridges == 1
    # Face incidence above checks coverage once cells are compatible. Check
    # compatibility directly on the integer realization by signed circuits.
    table = {}
    for tet in combinations(range(len(points)),4):
        det = oracle['orient'](*(points[j] for j in tet))
        table[tet] = (det > 0) - (det < 0)
    ordered = sorted(map(lambda t: tuple(sorted(t)), cells))
    assert all(table[t] for t in ordered)
    circuits = signs_oracle['signed_circuits'](len(points), table)
    assert not any(signs_oracle['incompatible_cells'](ordered, circuits))
    assert oracle['path_in_dual'](sorted(map(sorted,cells))) is None
    for apex in range(len(points)):
        starts = [i for i,f in enumerate(cycle) if apex not in f and apex in cycle[i-1]]
        if len(starts) == 1:
            i, = starts
            bases = [f for f in cycle[i:]+cycle[:i] if apex not in f]
            path = [sorted(f | {apex}) for f in bases]
            return {'original_cells':len(cells), 'cycle_lengths':lengths,
                    'original_bridges':bridges, 'apex':apex,
                    **verify(points, list(state.facets.values()), path)}
    raise AssertionError("no contiguous incident-facet interval")


if __name__ == '__main__':
    print(json.dumps(build()))
