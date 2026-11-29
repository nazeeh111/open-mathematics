"""Splice paths across the four separating triangles of the 84-point example."""
import json
from itertools import permutations
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read_pieces(faces):
    # In generator order each patch has four collar facets, then 37 core facets.
    host = []
    pieces = []
    for k in range(4):
        collar = faces[41*k:41*k+4]
        inner = faces[41*k+4:41*k+41]
        # The triangular hole is exactly the three boundary edges of the patch.
        edges = {}
        for face in inner:
            for v in face:
                e = face - {v}
                edges[e] = edges.get(e, 0) + 1
        seam = frozenset().union(*(e for e, n in edges.items() if n == 1))
        assert len(seam) == 3
        host.extend([*collar, seam])
        pieces.append((inner + [seam], seam))
    return host, pieces


def traversal(cells, cycle):
    n = len(cells)
    adj = [[j for j, b in enumerate(cells) if len(a & b) == 3] for a in cells]
    for row in adj:
        row.sort(key=lambda j: len(adj[j]))
    def grow(path, remaining):
        if not remaining:
            return path if not cycle or path[0] in adj[path[-1]] else None
        if cycle and len(path) > 1:
            available = remaining | {path[0], path[-1]}
            if any(sum(v in available for v in adj[u]) < 2 for u in remaining):
                return None
            if not any(v in remaining for v in adj[path[0]]):
                return None
        for j in adj[path[-1]]:
            if j in remaining:
                found = grow(path+[j], remaining-{j})
                if found is not None:
                    return found
        return None
    for i in range(1 if cycle else n):
        visit = grow([i], set(range(n))-{i})
        if visit is not None:
            yield [cells[j] for j in visit]


def pulling_orders(faces, cycle):
    for a in sorted(set().union(*faces)):
        cells = [f | {a} for f in faces if a not in f]
        yield from traversal(cells, cycle)


def splice(host, loop, seam, cycle):
    hi, = [i for i, s in enumerate(host) if seam <= s]
    gi, = [i for i, s in enumerate(loop) if seam <= s]
    h, g = host[hi], loop[gi]
    linked = loop[gi+1:] + loop[:gi]
    p, = h-seam
    q, = g-seam
    new = [seam-{i} | {p,q} for i in sorted(seam)]
    # Try the three port cells with the gadget chain inserted between two.
    for t in permutations(new):
        for chain in (linked, linked[::-1]):
            for k in (1, 2):
                path = host[:hi] + list(t[:k]) + chain + list(t[k:]) + host[hi+1:]
                if all(len(x&y)==3 for x,y in zip(path, path[1:] + (path[:1] if cycle else []))):
                    return path
    return None


def solve(host_faces, pieces, cycle):
    loops = [list(pulling_orders(faces, True)) for faces,_ in pieces]
    print('pulling cycle counts', [len(xs) for xs in loops], flush=True)
    def attach(host, i):
        if i == len(pieces):
            return host
        for loop in loops[i]:
            path = splice(host, loop, pieces[i][1], cycle)
            if path:
                result = attach(path, i+1)
                if result:
                    return result
        return None
    for host in pulling_orders(host_faces, cycle):
        result = attach(host, 0)
        if result:
            return result
    return None


def main():
    data = json.loads((HERE.parent/'hard-instance'/'polytope.json').read_text())
    host, parts = read_pieces([frozenset(f) for f in data['facets']])
    path = solve(host, parts, True)
    if path:
        print(len(path), 'tetrahedra in a dual Hamiltonian cycle')
        (HERE/'cycle.json').write_text(json.dumps([sorted(s) for s in path])+'\n')
    else:
        raise RuntimeError('no assembly with sampled pulling cycles')


if __name__ == '__main__':
    main()
