"""Verify the frozen Heawood coloring, edit distance, cover constraints and witnesses."""
from collections import defaultdict
from itertools import combinations, product
from pilot import direct_accepts, named_constraints

EDGES = [(i,7+(i+d)%7) for i in range(7) for d in (0,1,3)]
START = tuple((i+t)%7 for i in range(7) for t in (0,3,2))
TARGET = (3,6,1,1,4,3,2,5,4,3,6,5,4,1,6,3,1,2,6,2,1)
INCIDENT, WINDOWS = named_constraints(EDGES)
ZERO = {i for i,c in enumerate(START) if c==0}


def consistent(colors):
    return (all(colors[a] is None or colors[a]!=colors[b] for a,b in INCIDENT)
            and all(colors[a] is None or colors[b] is None or colors[a]!=colors[c]
                    or colors[b]!=colors[d] for (a,c),(b,d) in WINDOWS))


def extend(released):
    """Complete a partial coloring from 1..6. Branch on a minimum nonempty list."""
    z = [None if i in released else c for i,c in enumerate(START)]

    def search():
        best = None
        for i in released:
            if z[i] is not None:
                continue
            options = []
            for c in range(1,7):
                z[i] = c
                if consistent(z):
                    options.append(c)
            z[i] = None
            if not options:
                return None
            if best is None or len(options)<len(best[1]):
                best = i,options
        if best is None:
            return tuple(z)
        i,options = best
        for c in options:
            z[i] = c
            result = search()
            if result is not None:
                return result
        z[i] = None
        return None

    return search()


def force_two_classes(b):
    released = {i for i,c in enumerate(START) if c in (0,b)}
    z = [None if i in released else c for i,c in enumerate(START)]
    forced = {}
    for e in released:
        allowed = []
        for c in range(1,7):
            z[e] = c
            if consistent(z):
                allowed.append(c)
        z[e] = None
        if len(allowed)==1:
            forced[e] = allowed[0]
    for e,c in forced.items():
        z[e] = c
    assert not consistent(z)
    return sorted(forced)


def ordered_windows():
    adj = defaultdict(list)
    for i,(u,v) in enumerate(EDGES):
        adj[u].append((i,v))
        adj[v].append((i,u))

    def walk(vertices,edges):
        if len(edges)==4:
            yield vertices,edges
            return
        for i,w in adj[vertices[-1]]:
            if w not in vertices or (len(edges)==3 and w==vertices[0]):
                yield from walk(vertices+[w],edges+[i])

    return [(v,e) for u in adj for v,e in walk([u],[])]


def binary_tree(a,b,windows):
    # Record actual paths through edge midpoints. A lift transports each
    # equality along this specific path, even when the base has several sheets.
    paths = set()
    for e,f in INCIDENT:
        if {START[e],START[f]}=={a,b}:
            v, = set(EDGES[e]) & set(EDGES[f])
            paths.add((14+e,v,14+f))
    for v,es in windows:
        e,t,f,s = es
        if {START[e],START[f]}=={a,b} and START[t]==START[s] and START[t] not in (a,b):
            path = (14+e,v[1],14+t,v[2],14+f)
            paths.add(min(path,path[::-1]))
    nodes = {14+i for i,c in enumerate(START) if c in (a,b)}
    seen = {min(nodes)}
    for _ in range(len(nodes)):
        for p in paths:
            if p[0] in seen or p[-1] in seen:
                seen.update((p[0],p[-1]))
    assert nodes==seen and len(paths)==len(nodes)-1==5


def cover_charge(windows):
    # Each set lists the other edges of a single protected obstruction.
    witnesses = {
        0:[(1,3,5),(2,),(1,),(10,12,14),(2,6,7),(14,)],
        13:[(16,11,15),(8,12,6),(8,12,5),(8,),(15,),(14,)],
        17:[(3,),(1,2,9),(1,),(16,3,4),(15,),(16,18,3)],
    }
    routes = defaultdict(set)
    for root,alternatives in witnesses.items():
        for c,ids in enumerate(alternatives,1):
            assert ZERO.isdisjoint(ids)
            z = list(START)
            z[root] = c
            if len(ids)==1:
                f, = ids
                assert tuple(sorted((root,f))) in INCIDENT and z[root]==z[f]
                routes[f].add((root,f))
                continue
            seq = next(es for _,es in windows if set(es)=={root,*ids}
                       and z[es[0]]==z[es[2]] and z[es[1]]==z[es[3]])
            i = seq.index(root)
            for f in ids:
                j = seq.index(f)
                part = seq[i:j+1] if i<j else seq[j:i+1][::-1]
                routes[f].add(tuple(part))
    assert max(map(len,routes.values()))==2


def double_cover_witness():
    switches = {14,16,19}
    words = '54 33 42 11 44 33 22 55 64 33 66 55 44 21 16 55 12 26 66 32 11'.split()
    edges = [(u+14*j, v+14*(j ^ int(i in switches)))
             for i,(u,v) in enumerate(EDGES) for j in (0,1)]
    colors = tuple(int(c) for pair in words for c in pair)
    assert direct_accepts(edges,colors) and set(colors)==set(range(1,7))
    assert sum(c!=START[i//2] for i,c in enumerate(colors))==11
    neighbors = defaultdict(list)
    for u,v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    seen = {0}
    queue = [0]
    for u in queue:
        for v in neighbors[u]:
            if v not in seen:
                seen.add(v)
                queue.append(v)
    assert len(seen)==28


if __name__=='__main__':
    assert consistent(START) and direct_accepts(EDGES,START)
    assert consistent(TARGET) and direct_accepts(EDGES,TARGET)
    assert set(TARGET)==set(range(1,7))
    assert sum(a!=b for a,b in zip(START,TARGET))==6
    mid = tuple(TARGET[i] if i<3 else c for i,c in enumerate(START))
    assert consistent(mid) and direct_accepts(EDGES,mid)
    assert sum(a!=b for a,b in zip(mid,TARGET))==3
    for n in (0,1,2):
        for extra in combinations(sorted(set(range(21))-ZERO),n):
            assert extend(ZERO|set(extra)) is None
    for c in range(1,7):
        print('forced IDs with second class',c,force_two_classes(c))
    assert extend({i for i,x in enumerate(START) if x in (0,1,2)}) is not None
    for i,j in combinations(range(21),2):
        for a,b in product(range(7),repeat=2):
            z = list(START)
            z[i],z[j] = a,b
            assert tuple(z)==START or not consistent(z)
    walks = ordered_windows()
    for a,b in combinations(range(7),2):
        binary_tree(a,b,walks)
    cover_charge(walks)
    double_cover_witness()
    assert direct_accepts(EDGES,tuple(map(int,'231543254365416526631')))
    print('Distance to six colors: 6. Two three-edge steps attain it.')
    print('Minimum released color classes: 3. All 21 pair-constraint graphs are trees.')
    print('Cover edit lower bound: 3d + ceil(3d/2).')
