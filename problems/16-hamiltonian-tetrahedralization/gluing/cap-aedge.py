"""Audit marked-cap coverage on the 4-connected cores of McKay's a-edge catalogues."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from runpy import run_path
import sys

catalogue = Path(__file__).resolve().parents[1] / 'catalogue'
sys.path.insert(0, str(catalogue))
from edge_budget import primal_facets
from order50 import A_EDGES, pinned


def cycles(adj):
    """Delete a perfect matching on the degree-three vertices and test connectedness."""
    degree = list(map(len, adj))
    if min(degree) < 2:
        return
    assert max(degree) <= 3
    mate = {}
    def search(unused):
        if not unused:
            order = [0]
            u, v = -1, 0
            while True:
                w = next(x for x in adj[v] if x != u and x != mate.get(v))
                if w == 0:
                    break
                order.append(w)
                u, v = v, w
            if len(order) == len(adj):
                yield order
            return
        v = min(unused, key=lambda i: len(unused.intersection(adj[i])))
        for w in unused.intersection(adj[v]):
            mate[v], mate[w] = w, v
            yield from search(unused - {v,w})
            del mate[v], mate[w]
    yield from search({i for i,d in enumerate(degree) if d == 3})


def scan(rotation):
    triples, n = primal_facets(rotation)
    triangles = set(triples)
    edges = {pair for f in triangles for pair in combinations(f,2)}
    if any(t not in triangles and all(pair in edges for pair in combinations(t,2))
           for t in combinations(range(n),3)):
        return None
    f = [sum(1<<v for v in tri) for tri in triples]
    missing = {(i,1<<v) for i,t in enumerate(triples) for v in t}
    for cycle in cycles(rotation):
        for j,i in enumerate(cycle):
            label = f[i] & f[cycle[j-1]] & f[cycle[(j+1)%len(cycle)]]
            assert label.bit_count() == 1
            missing.discard((i,label))
    misses = len(missing)
    for a in range(n):
        if not missing:
            break
        keep = [i for i,t in enumerate(f) if not (t>>a)&1]
        index = {i:j for j,i in enumerate(keep)}
        adj = [[index[h] for h in rotation[i] if h in index] for i in keep]
        cells = [f[i] | 1<<a for i in keep]
        owners = {i:next(j for j,c in enumerate(cells) if c & f[i] == f[i]) for i,_ in missing}
        for cycle in cycles(adj):
            prev = {v:cycle[j-1] for j,v in enumerate(cycle)}
            succ = {v:cycle[(j+1)%len(cycle)] for j,v in enumerate(cycle)}
            for i,wanted in list(missing):
                j = owners[i]
                label = f[i] & cells[prev[j]] & cells[succ[j]]
                assert label.bit_count()==1
                if label != wanted:
                    missing.remove((i,wanted))
            if not missing:
                break
    return misses, sorted(missing)


placing = run_path(str(Path(__file__).with_name('cap-placing.py')))


def primal_rotation(rotation):
    """Walk each dual face to recover a cyclic neighbor list at each primal vertex."""
    incident = {}
    faces = []
    for a, neighbors in enumerate(rotation):
        for b in neighbors:
            if (a,b) in incident:
                continue
            face = []
            u,v = a,b
            while (u,v) not in incident:
                incident[u,v] = len(faces)
                face.append((u,v))
                row = rotation[v]
                u,v = v,row[(row.index(u)+1)%3]
            assert (u,v) == (a,b)
            faces.append(face)
    return [[incident[v,u] for u,v in face] for face in faces]


def audit(folder, order, ascii_only=False):
    path = folder / f'planarcubic_aedge_{order}.pc'
    count, digest = A_EDGES[order]
    pinned(path, order, count, digest)
    data = path.read_bytes()
    stats = Counter()
    for i in range(count):
        at = 15+i*(1+4*order)
        assert data[at] == order
        rows = [[v-1 for v in data[at+1+4*j:at+4+4*j]] for j in range(order)]
        if ascii_only:
            graph = primal_rotation(rows)
            # A separating triangle gives an edge with a third common neighbor.
            if all(sum(b in graph[j] for j in ring)==2 for ring in graph for b in ring):
                print(len(graph), ','.join(''.join(chr(97+b) for b in ring) for ring in graph))
            continue
        result = scan(rows)
        if result is None:
            continue
        stats['cores'] += 1
        misses, residual = result
        stats['prescribed boundary pairs unavailable'] += misses
        stats['residual pairs'] += len(residual)
        if residual:
            stats['residual cores'] += 1
            for mark, wanted in residual:
                facets, n = primal_facets(rows)
                w = placing["deletion_witness"](facets,n,mark,wanted)
                if w is None:
                    raise ValueError(('uncovered',order,i+1,mark,wanted))
                stats['repaired pairs'] += 1
                if stats['residual cores'] <= 3:
                    print('deletion repair',order,i+1,mark,wanted.bit_length()-1,w,flush=True)
    if ascii_only:
        return
    print(order,count,dict(stats),flush=True)
    assert stats['residual pairs'] == stats['repaired pairs']


if __name__ == '__main__':
    ascii_only = sys.argv[1:2] == ['--ascii']
    folder, *orders = sys.argv[2:] if ascii_only else sys.argv[1:]
    for arg in orders:
        audit(Path(folder),int(arg),ascii_only)
