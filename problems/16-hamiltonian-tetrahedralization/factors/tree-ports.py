"""Boundary cycles for arbitrary bridgeless cactus patches and marked facet edges."""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations, count, pairwise, product
import json
from pathlib import Path

SINGLE = [((a, b),) for a, b in combinations(range(4), 2)]
DOUBLE = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
STATES = SINGLE + DOUBLE
EMPTY = frozenset((1, 2, 3, 4, 6))
# In an empty sector the two true facets each own two ports and share a rung.
# These subsets prescribe the unused edge at one of those facets, in order:
# top left, top right, bottom left, bottom right, or the common rung.
TAGS = tuple(frozenset(t) for t in ((3,4), (1,2), (2,4), (1,3), (6,)))
SERIES = ((1, 4), (3, 6))
OUTER = (0, 5, 2, 7)
SWAP = (0, 2, 1, 3)


@cache
def join(indices, connectors, outer):
    """Join the paired path ends; reject incomplete joins and proper cycles."""
    adj = [[] for _ in range(4 * len(indices))]
    for j, state in enumerate(indices):
        for a, b in STATES[state]:
            a, b = 4*j+a, 4*j+b
            adj[a].append(b)
            adj[b].append(a)
    for a, b in connectors:
        if bool(adj[a]) != bool(adj[b]):
            return None
        if adj[a]:
            adj[a].append(b)
            adj[b].append(a)
    unseen = {i for i in range(len(adj)) if adj[i]}
    components = []
    while unseen:
        stack = [unseen.pop()]
        ends = []
        while stack:
            i = stack.pop()
            if len(adj[i]) == 1:
                ends.append(i)
            for j in adj[i]:
                if j in unseen:
                    unseen.remove(j)
                    stack.append(j)
        components.append(ends)
    if not outer:
        return components == [[]]
    if any(len(c) != 2 for c in components):
        return None
    pairs = tuple(sorted(tuple(sorted(outer.index(i) for i in c)) for c in components))
    return STATES.index(pairs)


def transpose(i):
    return STATES.index(tuple(sorted(tuple(sorted(SWAP[v] for v in pair)) for pair in STATES[i])))


@cache
def series(a, b):
    return frozenset(s for ids in product(a, b)
                     if (s := join(ids, SERIES, OUTER)) is not None)


def close_connectors(n):
    return tuple((4*i+j, 4*((i+1) % n)+j-1) for i in range(n) for j in (1, 3))


def ring(*sigs):
    return any(join(ids, close_connectors(len(ids)), ()) for ids in product(*sigs))


def closure():
    branches = {EMPTY}
    chains = set(branches)
    while True:
        longer = {series(a,b) for a,b in product(chains,branches)}
        next_branches = branches | {frozenset(map(transpose,s)) for s in longer}
        next_chains = chains | longer | next_branches
        if (branches,chains) == (next_branches,next_chains):
            return branches,chains
        branches,chains = next_branches,next_chains


def classify():
    A = EMPTY
    B = frozenset((0,1,4,5,6,7))
    C = frozenset((0,2,3,5,6,7))
    Aplus = A | {7}
    table = ((B,Aplus,C), (Aplus,B,C), (C,C,C))
    for i,a in enumerate((A,B,C)):
        for j,b in enumerate((A,B,C)):
            assert table[i][j] <= series(a,b)
            assert all(ring(t,a,b) for t in TAGS)
    assert [frozenset(map(transpose,s)) for s in (Aplus,B,C)] == [C,B,Aplus]
    branches, chains = closure()
    assert len(branches) == len(chains) == 11 and chains == branches
    assert all(ring(a,b,c) for a,b,c in product(chains,branches,branches))
    assert all(ring(t,a,b) for t,a,b in product(TAGS,chains,branches))
    print("11 reachable branch signatures and 11 reachable chain signatures;"
          " all 1331 unmarked and 605 marked joins have a spanning cycle.")


def selected(state, port):
    return any(port in pair for pair in STATES[state])


def combine_witnesses(parts, ids, connectors):
    ends = [f for ports,_ in parts for f in ports]
    edges = [edge for (_,choices),s in zip(parts,ids) for edge in choices[s]]
    for a, b in connectors:
        if selected(ids[a//4], a%4):
            edges.append((ends[a],ends[b]))
    return edges


def make_series(a, b):
    parts = (a,b)
    ends = a[0] + b[0]
    choices = {}
    for ids in product(a[1], b[1]):
        s = join(ids, SERIES, OUTER)
        if s is not None and s not in choices:
            choices[s] = combine_witnesses(parts, ids, SERIES)
    return ([ends[i] for i in OUTER], choices)


def witness(tree, tag=None):
    """A root list has >=3 sectors. [] means empty, a child list has >=2 sectors."""
    if len(tree) < 3 or (tag is not None and tree[0]):
        raise ValueError("a marked root must start at an empty sector of a ring")
    labels = count(2+len(tree))
    cells = []

    def branch(children, p, q, x, y):
        cells.append(tuple(sorted((p,q,x,y))))
        if not children:
            u, v = (tuple(sorted((z,x,y))) for z in (p,q))
            return [u,u,v,v], {s: ([] if s == 6 else [(u,v)]) for s in EMPTY}
        if len(children) < 2:
            raise ValueError("a nonempty branch requires at least two children")
        chain = [p] + [next(labels) for _ in children[1:]] + [q]
        pieces = [branch(t, x, y, a, b) for t,(a,b) in zip(children,pairwise(chain))]
        result = pieces[0]
        for piece in pieces[1:]:
            result = make_series(result,piece)
        ports, choices = result
        return [ports[i] for i in SWAP], {transpose(i): e for i,e in choices.items()}

    parts = [branch(t, 0, 1, 2+i, 2+(i+1)%len(tree)) for i,t in enumerate(tree)]
    if tag is not None:
        ports, choices = parts[0]
        parts[0] = ports, {s:e for s,e in choices.items() if s in TAGS[tag]}
    # Collapse all middle sectors into one chain before trying root joins.
    middle = parts[1]
    for piece in parts[2:-1]:
        middle = make_series(middle, piece)
    triple = parts[0], middle, parts[-1]
    connectors = close_connectors(3)
    ids = next(ids for ids in product(*(p[1] for p in triple))
               if join(ids, connectors, ()))
    edges = combine_witnesses(triple, ids, connectors)
    # Verify on the boundary extracted independently from the tetrahedron list.
    incidence = Counter(f for cell in cells for f in combinations(cell,3))
    assert set(incidence.values()) <= {1,2}
    faces = {f for f in incidence if incidence[f] == 1}
    graph = {f: set() for f in faces}
    for f,g in edges:
        assert len(set(f) & set(g)) == 2
        graph[f].add(g)
        graph[g].add(f)
    assert all(len(row) == 2 for row in graph.values())
    start = min(graph)
    route = [start]
    prev, here = None, start
    while True:
        nxt = min(graph[here] - {prev})
        if nxt == start:
            break
        route.append(nxt)
        prev, here = here, nxt
    assert set(route) == faces and len(route) == len(faces)
    if tag is not None:
        x, y = 2, 3
        u, v = sorted((0,x,y)), sorted((1,x,y))
        face, side = [(u,{0,x}),(u,{0,y}),(v,{1,x}),(v,{1,y}),(u,{x,y})][tag]
        assert all(side != set(face) & set(g) for g in graph[tuple(face)])
    return route


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--tree",type=Path,help="JSON list of ordered sectors; [] is empty")
    p.add_argument("--forbid",type=int,choices=range(5),help="unused edge at first empty sector")
    args = p.parse_args()
    classify()
    if args.tree:
        print(json.dumps(witness(json.loads(args.tree.read_text()),args.forbid)))
    else:
        sample = [[], [[],[[],[]]], [[],[],[],[[],[],[]]], [], [[],[]]]
        for shape in ([[],[],[]], sample):
            for tag in range(5):
                route = witness(shape,tag)
            print(f"Independently checked all five port restrictions on {len(route)} hull facets.")


if __name__ == "__main__":
    main()
