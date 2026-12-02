"""Replay cubic completions and the bridge obstruction with individual edge IDs."""
from collections import Counter, defaultdict
from itertools import combinations
from pilot import direct_accepts


def degrees(n, edges):
    counts = Counter(v for edge in edges for v in edge)
    return [counts[i] for i in range(n)]


def bridges(n, edges):
    nbr = defaultdict(list)
    for i, (x,y) in enumerate(edges):
        nbr[x].append((y,i))
        nbr[y].append((x,i))
    result = []
    for omit in range(len(edges)):
        queue = [0]
        reached = {0}
        for v in queue:
            for w,i in nbr[v]:
                if i != omit and w not in reached:
                    reached.add(w)
                    queue.append(w)
        if len(reached) != n:
            result.append(omit)
    return result


def matchings(n, edges):
    return [m for m in combinations(range(len(edges)), n//2)
            if sorted(v for i in m for v in edges[i]) == list(range(n))]


def complete_block(n, edges):
    deg = degrees(n, edges)
    assert all(d in (2,3) for d in deg) and not bridges(n, edges)
    ports = [i for i,d in enumerate(deg) if d == 2]
    if not ports:
        return n, edges.copy()
    if len(ports) == 1:
        return n+3, edges + [(ports[0],n),(n,n+1),(n,n+2),(n+1,n+2),(n+1,n+2)]
    ring = [(n+i,n+(i+1)%len(ports)) for i in range(len(ports))]
    return n+len(ports), edges + [(v,n+i) for i,v in enumerate(ports)] + ring


def check():
    lobe = [(0,1),(0,2),(1,2),(1,2)]
    for n, edges, expected in [
        (2, [(0,1)]*3, 0),
        (3, [(0,1),(1,2),(2,0)], 0),
        (2, [(0,1)]*2, 0),
        (3, lobe, 1),
    ]:
        order, completed = complete_block(n, edges)
        assert degrees(order, completed) == [3]*order
        assert len(bridges(order, completed)) == expected
        assert matchings(order, completed)
    graph = []
    colors = []
    for i in range(3):
        root = 1+3*i
        graph.append((0,root))
        graph.extend((root+u,root+v) for u,v in lobe)
        colors.extend([i,3,4,0,1])
    assert degrees(10,graph) == [3]*10
    assert len(bridges(10,graph)) == 3 and not matchings(10,graph)
    assert direct_accepts(graph,colors)
    print('Checked zero-, one-, two- and three-port completions.')
    print('Ten-vertex cubic control: no perfect matching, three bridges, five-color witness.')


if __name__ == '__main__':
    check()
