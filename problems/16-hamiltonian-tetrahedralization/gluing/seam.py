"""Check the 8-vertex seam example using only the Python standard library."""
from itertools import combinations, permutations


def dual(cells):
    cells = list(map(frozenset, cells))
    return {i: {j for j, t in enumerate(cells) if len(s & t) == 3}
            for i, s in enumerate(cells)}


def witness(graph):
    return next((p for p in permutations(graph)
                 if all(b in graph[a] for a, b in zip(p, p[1:]))), None)


if __name__ == "__main__":
    old = ["pabc", "xpac", "ypbc", "qabc", "qcar", "qcbr"]
    seam = old[1:3] + old[4:] + ["pqac", "pqbc", "pqab"]
    arm = old[2:] + ["xbpa", "xbac", "xbcp"]
    for name, cells in [("before", old), ("seam", seam), ("arm", arm)]:
        graph = dual(cells)
        path = witness(graph)
        print(name, [cells[i] for i in path] if path else None)
        assert bool(path) == (name == "arm")
    g = dual(seam)
    assert {(i,j) for i,j in combinations([0,1,2,3,6], 2) if j in g[i]} == {(2,3)}
