"""Cross-check the complete set of rotations by adding edges to spanning trees.

Run python3 six-map-crosscheck.py for six vertices, or pass 7 to check seven.
The generator and this cross-check share the rooted rotation code and facial
walk routine. Their generation paths are different.
"""
from itertools import combinations
from pathlib import Path
from runpy import run_path
import sys

library = run_path(str(Path(__file__).with_name('six-maps.py')))
canonical = library['canonical']
faces = library['faces']


def plane_trees(n):
    trees = {((0,), (0,))}
    for size in range(2, n):
        children = set()
        for rows in trees:
            for vertex, row in enumerate(rows):
                for corner in range(len(row)):
                    child = [list(r) for r in rows] + [[size-1]]
                    child[vertex].insert(corner, size-1)
                    children.add(canonical(child))
        trees = children
    return trees


def spanning_completions(trees, n):
    level = trees
    result = set()
    for edge in range(n-1, 3*n-5):
        following = set()
        for rows in level:
            walks = list(faces(rows))
            if all(len({v for v, _ in walk}) == len(walk) for walk in walks):
                result.add(rows)
            if edge == 3*n-6:
                continue
            for walk in walks:
                for (u, i), (v, j) in combinations(walk, 2):
                    if u == v:
                        continue
                    child = [list(row) for row in rows]
                    child[u].insert(i, edge)
                    child[v].insert(j, edge)
                    # All vertices are present, so a digon would stay empty.
                    if all(len(f)>2 for f in faces(child)):
                        following.add(canonical(child))
        level = following
    return result


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv)>1 else 6
    assert n >= 3
    trees = plane_trees(n)
    maps = spanning_completions(trees, n)
    assert maps == set(library['generate'](n))
    print(f'{len(trees)} plane spanning trees, {len(maps)} maps recovered exactly')
