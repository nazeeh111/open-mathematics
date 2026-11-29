"""Search placing tetrahedralizations and exact convex 2-to-3 flips. Requires z3-solver."""
import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import random
import time


class Geometry:
    def __init__(self, vertices):
        self.points = vertices

    @lru_cache(maxsize=200000)
    def plane(self, face):
        a, b, c = (self.points[i] for i in face)
        x, y, z = (b[i] - a[i] for i in range(3))
        u, v, w = (c[i] - a[i] for i in range(3))
        normal = (y*w-z*v, z*u-x*w, x*v-y*u)
        return (*normal, -sum(n*t for n, t in zip(normal, a)))

    def side(self, face, i):
        x, y, z, t = self.plane(face)
        a, b, c = self.points[i]
        return x*a + y*b + z*c + t

    def place(self, order):
        hull = {}
        cells = []
        # Each boundary triangle stores the inward sign of its current inner cell.
        def insert(cell):
            cell = tuple(sorted(cell))
            cells.append(cell)
            for vertex in cell:
                face = tuple(j for j in cell if j != vertex)
                if face in hull:
                    del hull[face]
                else:
                    side = self.side(face, vertex)
                    if not side:
                        raise ValueError("degenerate insertion")
                    hull[face] = 1 if side > 0 else -1
        insert(order[:4])
        for i in order[4:]:
            visible = [face for face, sign in hull.items() if sign*self.side(face, i) < 0]
            if not visible:
                raise ValueError("point failed external insertion")
            for face in visible:
                insert((*face, i))
        return cells, set(hull)

    def flip(self, left, right):
        seam = sorted(set(left) & set(right))
        a, = set(left) - set(right)
        b, = set(right) - set(left)
        # Ordered edge cycle gives same strict sign iff ab meets the interior of seam.
        signs = [self.side((a,b,seam[k]),seam[(k+1)%3]) for k in range(3)]
        if min(signs) > 0 or max(signs) < 0:
            return [tuple(sorted((a,b,seam[k],seam[(k+1)%3]))) for k in range(3)]
        return None


def dual(cells):
    owners = defaultdict(list)
    for i, t in enumerate(cells):
        for f in combinations(t, 3):
            owners[f].append(i)
    adj = [set() for _ in cells]
    for pair in owners.values():
        if len(pair) == 2:
            i, j = pair
            adj[i].add(j)
            adj[j].add(i)
    return adj


def improve(geo, cells, random_flips, rng):
    for _ in range(len(cells) + random_flips):
        adj = dual(cells)
        ears = [i for i, v in enumerate(adj) if len(v) == 1]
        moves = [(i, next(iter(adj[i]))) for i in ears]
        if not moves and random_flips > 0:
            moves = [(i,j) for i, v in enumerate(adj) for j in v if i < j]
            random_flips -= 1
        rng.shuffle(moves)
        for i,j in moves:
            replacement = geo.flip(cells[i], cells[j])
            if replacement:
                cells = [c for k,c in enumerate(cells) if k not in {i,j}] + replacement
                break
        else:
            return cells
    return cells


def hamilton(adj, timeout):
    import z3
    n = len(adj)
    if n == 1:
        return [0]
    if sum(len(a) == 1 for a in adj) > 2:
        return None
    # A dummy adjacent to every vertex closes both endpoints into a cycle.
    edges = [(i,j) for i,row in enumerate(adj) for j in sorted(row) if i < j]
    edges += [(i,n) for i in range(n)]
    solver = z3.Solver()
    active = [z3.Bool(f'e{k}') for k in range(len(edges))]
    inc = [[] for _ in range(n+1)]
    for var, (i,j) in zip(active, edges):
        inc[i].append((var, 1))
        inc[j].append((var, 1))
    for row in inc:
        solver.add(z3.PbEq(row, 2))
    end = time.monotonic() + timeout
    while time.monotonic() < end:
        solver.set(timeout=max(1, int(1000*(end-time.monotonic()))))
        if solver.check() != z3.sat:
            return None
        model = solver.model()
        neighbors = [[] for _ in range(n+1)]
        for var, (i,j) in zip(active, edges):
            if z3.is_true(model[var]):
                neighbors[i].append(j)
                neighbors[j].append(i)
        covered = set()
        for start in [n] + list(range(n)):
            if start in covered:
                continue
            path = [start]
            prev, curr = start, neighbors[start][0]
            while curr != start:
                path.append(curr)
                a,b = neighbors[curr]
                prev, curr = curr, b if a == prev else a
            if len(path) == n+1:
                return path[1:]
            component = set(path)
            covered.update(component)
            outgoing = [v for v,(i,j) in zip(active,edges) if (i in component) != (j in component)]
            solver.add(z3.Or(outgoing))
    return None


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--trials", type=int, default=100)
    ap.add_argument("--seconds", type=float, default=10)
    args = ap.parse_args()
    data = json.loads(args.input.read_text())
    geo = Geometry(data['vertices'])
    hull = set(tuple(sorted(f)) for f in data['facets'])
    for seed in range(args.seed, args.seed+args.trials):
        rng = random.Random(seed)
        order = list(range(len(geo.points)))
        rng.shuffle(order)
        if geo.side(tuple(order[:3]), order[3]) == 0:
            continue
        cells, boundary = geo.place(order)
        if boundary != hull:
            raise ValueError("expected strictly simplicial hull")
        cells = improve(geo, cells, 5*(seed%10), rng)
        adj = dual(cells)
        start = time.monotonic()
        path = hamilton(adj, args.seconds)
        print(f'seed {seed} cells {len(cells)} ears {sum(len(row)==1 for row in adj)} '
              f'HP {path is not None} time {time.monotonic()-start:.2f}', flush=True)
        if path is not None:
            assert sorted(path) == list(range(len(cells)))
            assert all(j in adj[i] for i,j in zip(path,path[1:]))
            args.output.write_text(json.dumps({'seed':seed, 'cells_in_path_order':[cells[i] for i in path]})+'\n')
            return
    raise SystemExit("no witness found in these trials")

if __name__ == '__main__':
    main()
