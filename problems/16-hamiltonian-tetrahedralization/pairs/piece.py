"""Local maps and path covers for the paired-edge reduction.

Use Python 3.10 or later without -O. All indices are zero based.
"""
from collections import defaultdict
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")

HERE = Path(__file__).resolve().parent

# Faces of the 20-site sphere, in cyclic order, read across the rows.
K = [
    (0,1,2), (0,2,3), (0,3,4), (0,4,5),
    (0,5,6), (0,6,1), (1,6,7), (1,7,8),
    (1,8,9), (1,9,10), (1,10,11), (1,11,2),
    (2,11,12), (2,12,13), (2,13,14), (2,14,15),
    (2,15,3), (3,15,10), (3,10,9), (3,9,4),
    (4,9,5), (5,9,8), (5,8,7), (5,7,6),
    (10,15,16), (10,16,17), (10,17,18), (10,18,13),
    (10,13,12), (10,12,11), (13,18,19), (13,19,14),
    (14,19,15), (15,19,16), (16,19,17), (17,19,18),
]
COLOR = [0,1,2,1,2,1,2,0,2,0,2,0,1,0,1,0,1,0,1,2]
ROOT = 10
# Each row is a center followed by the four neighbors of a closed sector.
MARKS = [(0,3,4,5,6), (9,8,5,4,3), (13,2,12,10,18), (15,2,14,19,16)]
# In particular K[ROOT] = (1,10,11). Its neighbor 9 is across {1,10}.
FORCE = (1,10)


def sides(t):
    return zip(t, t[1:]+t[:1])


def key(*verts):
    return tuple(sorted(verts))


def index(faces):
    return {key(*f): j for j, f in enumerate(faces)}


def graph(faces):
    links = defaultdict(list)
    for i, t in enumerate(faces):
        for a, b in sides(t):
            links[key(a,b)].append(i)
    assert all(len(l) == 2 for l in links.values())
    adj = [[] for _ in faces]
    for a, b in links.values():
        adj[a].append(b)
        adj[b].append(a)
    assert all(len(set(s)) == 3 for s in adj)
    return links, list(map(sorted, adj))


def sphere(faces, colors=None):
    """Orient and verify a closed connected triangulated sphere."""
    n = max(map(max, faces))+1
    assert set().union(*map(set, faces)) == set(range(n))
    assert len(index(faces)) == len(faces) == 2*n-4
    assert all(len(set(t)) == len(t) == 3 for t in faces)
    if colors is not None:
        assert all({colors[i] for i in f} == {0,1,2} for f in faces)
    links, adj = graph(faces)
    orient = {0: tuple(faces[0])}
    queue = [0]
    for i in queue:
        for a, b in sides(orient[i]):
            j, = set(links[key(a,b)])-{i}
            if j not in orient:
                queue.append(j)
                w, = set(faces[j])-{a,b}
                orient[j] = (b,a,w)
            assert (b,a) in set(sides(orient[j]))
    assert len(orient) == len(faces)
    for x in range(n):
        link = {}
        for t in orient.values():
            if x in t:
                i = t.index(x)
                link[t[(i+1)%3]] = t[(i+2)%3]
        u = min(link)
        v = link.pop(u)
        while v != u:
            v = link.pop(v)
        assert not link
    return [orient[i] for i in range(len(faces))]


def split(faces, marks):
    """Replace three consecutive triangles and append two per mark."""
    sites = max(map(max, faces))+1
    out, ids = list(faces), index(faces)
    assert len({r[0] for r in marks}) == len(marks)
    touched, pair_endpoints, diagonals = set(), set(), set()
    links, _ = graph(faces)
    for i, (x,a,b,c,d) in enumerate(marks):
        h = sites+i
        fan = [t for t in faces if x in t]
        assert len(fan) == 6 and len({x,a,b,c,d}) == 5
        assert key(a,d) not in links and key(a,d) not in diagonals
        diagonals.add(key(a,d))
        for z in (a,d):
            for j in links[key(x,z)]:
                assert j not in pair_endpoints
                pair_endpoints.add(j)
        for u,v in [(a,b),(b,c),(c,d)]:
            j = ids[key(x,u,v)]
            assert j not in touched
            touched.add(j)
            out[j] = tuple(h if k==x else k for k in faces[j])
        out.extend([(x,h,a), (x,h,d)])
    return sphere(out)


def cycles(adj, root):
    """Undirected orders modulo rotation and reversal, by simple paths."""
    seen, path = {root}, [root]

    def extend(at):
        if len(seen) == len(adj):
            if at in adj[root] and path[1] < at:
                yield path.copy()
            return
        # An unused node needs two incident edges in the continuation.
        for j, nb in enumerate(adj):
            if j not in seen and sum(k not in seen or k in (at,root) for k in nb) < 2:
                return
        for b in adj[at]:
            if b not in seen:
                path.append(b)
                seen.add(b)
                yield from extend(b)
                seen.remove(b)
                path.pop()
    yield from extend(root)


def checked_orders(faces, root, pairs=()):
    links, adj = graph(faces)
    table = defaultdict(list)
    for order in cycles(adj, root):
        miss, = set(adj[root])-{order[1],order[-1]}
        selected = {key(*e) for e in sides(order)}
        bad = ''.join(str(int(all(key(*links[key(x,k)]) not in selected for k in (a,b))))
                      for x,a,_,_,b in pairs)
        table[miss,bad].append(order)
    return table


# Port numbers (a,b,c,L,R) = (0,1,2,6,4). A and C are the two
# ends of an old edge. T and N designate tree and nontree edges.
HALF = {
    "AL": [[0,7,8,3,4,5,6],[1,2]],
    "AR": [[0,7,6,5,8,3,4],[1,2]],
    "CL": [[0,1],[2,3,4,5,8,7,6]],
    "CR": [[0,1],[2,3,8,7,6,5,4]],
    "T":  [[0,7,6],[1,2,3,8,5,4]],
    "N":  [[6,7,0,1,2,3,8,5,4]]
}


def check_half():
    expected = {"AL": [(0,6),(1,2)], "AR": [(0,4),(1,2)],
                "CL": [(0,1),(2,6)], "CR": [(0,1),(2,4)],
                "T": [(0,6),(1,4)], "N": [(6,4)]}
    graph_edges = set(map(lambda e:key(*e),sides(list(range(8))))) | {(3,8),(5,8),(7,8)}
    for k, family in HALF.items():
        assert [(row[0],row[-1]) for row in family] == expected[k]
        assert sorted(sum(family, [])) == list(range(9))
        assert all(key(a,b) in graph_edges for row in family for a,b in zip(row,row[1:]))
        if k in {"AL","AR","T"}:
            assert any(row[:2] == [1,2] for row in family)


def local(verbose=False):
    """Return one witness per allowed turn in each of the two maps."""
    assert all(set(sides(a)) == set(sides(b)) for a,b in zip(sphere(K,COLOR),K))
    assert COLOR.count(0)>0 and all(COLOR[x]==0 for x,*_ in MARKS)
    assert all(set(K[ROOT]).isdisjoint({x,a,b}) for x,a,_,_,b in MARKS)
    T = split(K, MARKS)
    assert set(T[ROOT]) == set(K[ROOT]) and len(T)==44
    left = checked_orders(K, ROOT, MARKS)
    right = checked_orders(T, ROOT)
    assert {k:len(v) for k,v in left.items()} == {
        (11,"0000"):80, (29,"0000"):30,
        **{(9,b):5 for b in ("1000","1100","0010","0011","0001","0100")}}
    assert {k:len(v) for k,v in right.items()} == {(9,""):12,(11,""):56,(29,""):20}
    assert set(graph(K)[0][FORCE]) == {ROOT,9}
    assert graph(K)[1][ROOT] == graph(T)[1][ROOT] == [9,11,29]
    check_half()
    if verbose:
        for name, rows in [("K",left),("T",right)]:
            for (turn,bad), seqs in sorted(rows.items()):
                print(name, "miss",turn,"violations",bad or "-","orders",len(seqs))
    return {turn:seqs[0] for (turn,bad),seqs in left.items() if bad=="0000"}, \
        {turn:seqs[0] for (turn,_),seqs in right.items()}


if __name__ == '__main__':
    local(True)
