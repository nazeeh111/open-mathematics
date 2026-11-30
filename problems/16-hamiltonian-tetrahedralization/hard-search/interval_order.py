"""Decide whether a placing Hamiltonian path contains every prefix mesh as an interval."""
import argparse
from functools import lru_cache
import json
from pathlib import Path

from cap_order import cap_geometry
from search import Geometry


def orientations(tree, vertices):
    """List spanning paths of a connected subtree, oriented from an outer endpoint."""
    neighbors = {v: set(tree[v]) & vertices for v in vertices}
    if any(len(row) > 2 for row in neighbors.values()):
        return []
    walks = []
    for end in sorted(v for v in vertices if len(neighbors[v]) <= 1):
        path = [end]
        while len(path) < len(vertices):
            nxt, = neighbors[path[-1]].difference(path[-2:])
            path.append(nxt)
        walks.append(tuple(path))
    return walks


def end_runs(tree):
    vertices = set(tree)
    for path in orientations(tree, vertices):
        yield path, ()
        yield (), path
    # Two paths partition a tree exactly by omitting their unique connecting edge.
    for a in sorted(tree):
        for b in sorted(v for v in tree[a] if a < v):
            first = {a}
            pending = [a]
            while pending:
                u = pending.pop()
                for v in tree[u]:
                    if v not in first and (u,v) != (a,b):
                        first.add(v)
                        pending.append(v)
            for left in orientations(tree,first):
                for right in orientations(tree,vertices-first):
                    yield left, right
                    yield right, left


def search(points, facets):
    full, boundary, delete = cap_geometry(points,facets)

    @lru_cache(None)
    def options(left, boundary, v):
        rest, previous, tree = delete(left,boundary,v)
        return rest, previous, tuple(end_runs(tree))

    @lru_cache(None)
    def visit(left, boundary, first, last):
        if left.bit_count() == 4:
            cell = tuple(i for i in range(len(points)) if left >> i & 1)
            return cell, (cell,)
        for v in range(len(points)):
            if not (left >> v & 1):
                continue
            rest, previous, runs = options(left,boundary,v)

            def permitted(port, run):
                if port is None:
                    return True
                if not run:
                    return v not in port
                return v in port and set(port) <= {*run[0],v}

            for before,after in runs:
                if not (permitted(first,before) and permitted(last,after)):
                    continue
                answer = visit(rest, previous, before[-1] if before else first,
                               after[-1] if after else last)
                if answer is not None:
                    order,cells = answer
                    prefix = tuple(tuple(sorted((*face,v))) for face in before)
                    suffix = tuple(tuple(sorted((*face,v))) for face in reversed(after))
                    return (*order,v), prefix+cells+suffix
        return None

    result = visit(full,boundary,None,None)
    return result, visit.cache_info().misses


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input",type=Path)
    parser.add_argument("--save",type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    result, states = search(data["vertices"],data["facets"])
    print("found",result is not None,"states",states)
    if result is not None:
        order,cells = result
        replay,_ = Geometry(data["vertices"]).place(order)
        assert len(cells)==len(replay) and set(cells)==set(replay)
        assert all(len(set(a)&set(b))==3 for a,b in zip(cells,cells[1:]))
        for size in range(4,len(order)+1):
            placed = set(order[:size])
            indices = [i for i,c in enumerate(cells) if set(c)<=placed]
            assert indices == list(range(indices[0],indices[-1]+1))
        if args.save:
            args.save.write_text(json.dumps(dict(placing_order=order,cells_in_path_order=cells))+'\n')
