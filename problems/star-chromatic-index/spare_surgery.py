"""Construct local transfers from a star five-coloring and verify small certificates."""
from collections import Counter, deque
from itertools import combinations, product
from pilot import accepts_constraints, direct_accepts, named_constraints

PALETTE = frozenset(range(6))


def schedule(blank, arms, target, forbidden):
    """Shortest schedule of individual transfers of a class into a vacant name."""
    initial = (blank,frozenset(arms))
    paths = {initial:()}
    queue = deque([initial])
    while queue:
        state = queue.popleft()
        vacant, labels = state
        if vacant==target and labels.isdisjoint(forbidden):
            return paths[state]
        for source in sorted(PALETTE-{vacant}):
            moved = (labels-{source})|{vacant} if source in labels else labels
            other = (source,moved)
            if other not in paths:
                paths[other] = paths[state]+((source,vacant),)
                queue.append(other)
    raise AssertionError('unreachable transfer target')


def edge_layers(edges, root):
    incident = {}
    for e,(u,v) in enumerate(edges):
        incident.setdefault(u,[]).append(e)
        incident.setdefault(v,[]).append(e)
    queue = list(incident.get(root,[]))
    distance = dict.fromkeys(queue,0)
    for e in queue:
        for u in edges[e]:
            for f in incident[u]:
                if f not in distance:
                    distance[f] = distance[e]+1
                    queue.append(f)
    return distance


def apply_local(colors, layers, transfers):
    for j,(old,new) in enumerate(transfers):
        radius = 1+2*(len(transfers)-1-j)
        for e,d in layers.items():
            if d<=radius and colors[e]==old:
                colors[e] = new


def insert_center(edges, old, ports):
    """Attach a new cubic center to three distinct, six-separated ports (integer IDs)."""
    layers = [edge_layers(edges,u) for u in ports]
    flank = [{old[e] for e,d in layer.items() if d==0} for layer in layers]
    assert len(set(ports))==3 and all(len(a)<=2 for a in flank) and set(old)<=set(range(5))
    for i,j in combinations(range(3),2):
        assert all(layers[i].get(e,5)>=5 for e,d in layers[j].items() if d==0)
    i,j = next((i,j) for i,j in combinations(range(3),2) if len(flank[i]|flank[j])<=3)
    free = sorted(set(range(5))-(flank[i]|flank[j]))
    colors = list(old)
    spokes = [5]*3
    for s,c in zip((i,j),free[:2]):
        apply_local(colors,layers[s],[(c,5)])
        spokes[s] = c
    center = 1+max([*ports,*(v for edge in edges for v in edge)])
    return edges+[(v,center) for v in ports],colors+spokes


def replay():
    for k in range(3):
        hist = Counter(len(schedule(b,a,0,{1,2})) for b in PALETTE
                       for a in combinations(sorted(PALETTE-{b}),k))
        assert max(hist)==(1,3,5)[k]
        print(k,'incident labels, schedule lengths',dict(sorted(hist.items())))
    edges = [(i,(i+1)%18) for i in range(18)]
    old = [i%3 for i in range(18)]
    graph,colors = insert_center(edges,old,[0,6,12])
    assert accepts_constraints(named_constraints(graph),colors) and direct_accepts(graph,colors)
    # Exercise every port-palette triple in the argument for two transfers.
    sets = list(map(set,combinations(range(5),2)))
    for a,b,c in product(sets,repeat=3):
        assert min(len(x|y) for x,y in ((a,b),(a,c),(b,c)))<=3
    print('All 1000 cubic port triples and the distance-six cycle fixture pass.')


if __name__=='__main__':
    replay()
