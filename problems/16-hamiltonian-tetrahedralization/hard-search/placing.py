"""Decide whether a supplied tetrahedralization has a vertex placing order."""
import argparse
import json
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path

from search import Geometry


def removal_constraints(points, cells):
    geo = Geometry(points)
    n = len(points)
    constraints = defaultdict(list)
    for cell in cells:
        for v in cell:
            face = tuple(i for i in cell if i != v)
            inside = geo.side(face, v)
            blockers = sum(1 << w for w in range(n)
                           if w != v and inside * geo.side(face, w) > 0)
            if blockers:
                constraints[v].append((sum(1 << i for i in face), blockers))

    return constraints


def removable(v, left, constraints):
    return all((left & face) != face or not (left & blockers)
               for face, blockers in constraints[v])


def placing_order(points, mesh):
    cells = [tuple(sorted(t)) for t in mesh]
    n = len(points)
    full = (1 << n)-1
    constraints = removal_constraints(points, cells)
    for base in cells:
        left = full
        removed = []
        while left.bit_count() > 4:
            for v in range(n):
                if v in base or not (left >> v & 1):
                    continue
                if removable(v, left, constraints):
                    removed.append(v)
                    left ^= 1 << v
                    break
            else:
                break
        if left.bit_count() == 4:
            order = list(base) + removed[::-1]
            replay, _ = Geometry(points).place(order)
            if set(replay) != set(cells):
                raise ValueError("placement replay disagrees with input")
            return order
    return None


def chronological_order(points, mesh):
    """Try every possible last cap consistent with a specified terminal tetrahedron."""
    cells = [tuple(sorted(t)) for t in mesh]
    masks = [sum(1 << i for i in c) for c in cells]
    constraints = removal_constraints(points, cells)
    owners = defaultdict(set)
    for i,c in enumerate(cells):
        for face in combinations(c,3):
            owners[face].add(i)
    adjacent = [set.union(*(owners[f] for f in combinations(c,3)))-{i}
                for i,c in enumerate(cells)]
    by_vertex = [{i for i,c in enumerate(cells) if v in c} for v in range(len(points))]

    @lru_cache(None)
    def visit(left, terminal):
        if left.bit_count() == 4:
            return tuple(v for v in range(len(points)) if left >> v & 1)
        candidates = cells[terminal] if terminal is not None else range(len(points))
        for v in candidates:
            if not removable(v, left, constraints):
                continue
            cap = {i for i in by_vertex[v] if masks[i] & left == masks[i]}
            if not cap:
                continue
            # A removable vertex gives a connected polygon triangulation's dual tree.
            if any(len(adjacent[i] & cap) > 2 for i in cap):
                continue
            ends = {i for i in cap if len(adjacent[i] & cap) <= 1}
            if terminal is not None and terminal not in ends:
                continue
            entries = ends - {terminal} if terminal is not None and len(cap)>1 else ends
            for entry in sorted(entries):
                face = tuple(w for w in cells[entry] if w != v)
                for old in owners[face]-{entry}:
                    if masks[old] & left != masks[old]:
                        continue
                    order = visit(left ^ (1 << v), old)
                    if order is not None:
                        return (*order,v)
        return None

    order = visit((1 << len(points))-1, None)
    return order, visit.cache_info().misses


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("polytope", type=Path)
    p.add_argument("meshes", type=Path, nargs="+")
    args = p.parse_args()
    points = json.loads(args.polytope.read_text())["vertices"]
    for source in args.meshes:
        data = json.loads(source.read_text())
        mesh = data["cells_in_path_order"] if isinstance(data,dict) else data
        if isinstance(data,dict) and "placing_order" in data:
            order = data["placing_order"]
            assert sorted(order) == list(range(len(points)))
            replay, _ = Geometry(points).place(order)
            assert set(replay) == {tuple(sorted(c)) for c in mesh}
            print(source.name, "supplied order reproduces all cells")
        recovered = placing_order(points, mesh)
        print(source.name, "placing:", recovered is not None)
        if recovered is not None:
            order, count = chronological_order(points, mesh)
            print(source.name, "chronological:", order, "states:", count)
