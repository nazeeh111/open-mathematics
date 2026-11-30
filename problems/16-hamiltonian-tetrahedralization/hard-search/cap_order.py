"""Search all placing orders for a Hamiltonian path monotone in insertion stage.
Input requires extreme vertices in uniform position and triangular hull facets.
"""
import argparse
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path

from search import Geometry


def cap_geometry(points, facets):
    geometry = Geometry(points)
    all_vertices = (1 << len(points))-1
    if len(points) < 4 or any(geometry.side((i,j,k), l) == 0
                              for i,j,k,l in combinations(range(len(points)),4)):
        raise ValueError("expected a full-dimensional input with no four coplanar vertices")

    @lru_cache(None)
    def positive(face):
        return sum(1 << i for i in range(len(points)) if geometry.side(face,i) > 0)

    boundary = frozenset(tuple(sorted(f)) for f in facets)
    if len(boundary) != 2*len(points)-4 or set().union(*boundary) != set(range(len(points))):
        raise ValueError("incomplete simplicial boundary")
    for facet in boundary:
        outside = all_vertices ^ sum(1 << i for i in facet)
        if positive(facet) not in (0, outside):
            raise ValueError("boundary triangle lacks a supporting plane")

    @lru_cache(None)
    def delete(left, boundary, v):
        incident = [f for f in boundary if v in f]
        rim = sorted(set().union(*incident)-{v})
        remainder = left ^ (1 << v)
        cap = []
        for f in combinations(rim,3):
            same_side = positive(f)
            if not (same_side >> v & 1):
                same_side = all_vertices ^ same_side ^ sum(1 << i for i in f)
            if not same_side & remainder:
                cap.append(f)
        if len(cap) != len(rim)-2:
            raise ValueError("uniform convex input or boundary assumption failed")
        adjacent = {f:[g for g in cap if g != f and len(set(f)&set(g))==2]
                    for f in cap}
        return remainder, (boundary-set(incident))|frozenset(cap), adjacent

    return all_vertices, boundary, delete


def chronological_mesh(points, facets, target=None):
    all_vertices, boundary, delete = cap_geometry(points, facets)
    failed = set()

    def recurse(left, boundary, target):
        if left.bit_count() == 4:
            base = [i for i in range(len(points)) if left >> i & 1]
            return base, [tuple(base)]
        state = (left,target)
        if state in failed:
            return None
        candidates = target if target is not None else range(len(points))
        for v in candidates:
            remainder, previous, adjacent = delete(left, boundary, v)
            cap = list(adjacent)
            if any(len(row)>2 for row in adjacent.values()):
                continue
            ends = [f for f in cap if len(adjacent[f])<=1]
            for finish in ends:
                if target is not None and not set(target) <= {*finish,v}:
                    continue
                last_to_first = [finish]
                while len(last_to_first) < len(cap):
                    next_face, = [g for g in adjacent[last_to_first[-1]]
                                  if g not in last_to_first[-2:]]
                    last_to_first.append(next_face)
                result = recurse(remainder, previous, last_to_first[-1])
                if result is not None:
                    order,cells = result
                    order.append(v)
                    cells.extend(tuple(sorted((*f,v))) for f in reversed(last_to_first))
                    return order,cells
        failed.add(state)
        return None

    if target is not None and target not in boundary:
        raise ValueError("prescribed triangle must be a boundary facet")
    return recurse(all_vertices, boundary, target), len(failed)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input",type=Path)
    parser.add_argument("--save",type=Path)
    parser.add_argument("--end-facet", type=int, nargs=3)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    target = tuple(sorted(args.end_facet)) if args.end_facet else None
    result, states = chronological_mesh(data["vertices"], data["facets"], target)
    print("found",result is not None,"exhausted states",states,flush=True)
    if result:
        order,cells = result
        replay,boundary = Geometry(data["vertices"]).place(order)
        assert len(cells) == len(replay) and set(cells) == set(replay)
        stages = [max(order.index(v) for v in cell) for cell in cells]
        assert stages == sorted(stages)
        assert set(target or ()) <= set(cells[-1])
        assert all(len(set(a)&set(b))==3 for a,b in zip(cells,cells[1:]))
        if args.save:
            args.save.write_text(json.dumps(dict(placing_order=order,cells_in_path_order=cells))+'\n')
