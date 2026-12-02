"""Exact binary-palette repair and a bridgeless one-port control."""
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path

from pilot import accepts_constraints, named_constraints


def binary_components(constraints, colors, pair):
    """Keep all edges with labels outside the pair fixed; None means infeasible."""
    free = {e for e,c in enumerate(colors) if c in pair}
    neighbors = {e:set() for e in free}
    incident, windows = constraints

    def constrain(i, j):
        if i in free and j in free:
            neighbors[i].add(j)
            neighbors[j].add(i)
            return True
        return i in free or j in free or colors[i] != colors[j]

    for i,j in incident:
        if not constrain(i,j):
            return None
    for pairs in windows:
        # An opposite pair in different palettes can never agree.
        if any((i in free)!=(j in free) for i,j in pairs):
            continue
        if any(i not in free and colors[i]!=colors[j] for i,j in pairs):
            continue
        variable = [(i,j) for i,j in pairs if i in free]
        # All fixed and equal, or all free (properness forces alternation).
        if len(variable)!=1:
            return None
        constrain(*variable[0])

    components = []
    parity = {}
    for root in sorted(free):
        if root in parity:
            continue
        queue = [root]
        parity[root] = 0
        for i in queue:
            for j in neighbors[i]:
                if j not in parity:
                    parity[j] = 1-parity[i]
                    queue.append(j)
                elif parity[j]==parity[i]:
                    return None
        components.append(queue)
    return parity, components


def repairs(constraints, original, r, pair):
    trial = original + [r]
    result = binary_components(constraints,trial,pair)
    if result is None:
        return None
    parity, components = result
    for block in components:
        # If this block contains the pendant, orient it to its requested label.
        if len(original) in block:
            flip = parity[len(original)] ^ pair.index(r)
        else:
            changed = sum(pair[parity[i]] != original[i] for i in block)
            flip = int(2*changed > len(block))
        for i in block:
            trial[i] = pair[parity[i] ^ flip]
    assert accepts_constraints(constraints,trial)
    return trial


def connected_after_deletion(edges, n, deleted):
    adjacency = defaultdict(list)
    for i,(a,b) in enumerate(edges):
        if i!=deleted:
            adjacency[a].append(b)
            adjacency[b].append(a)
    queue = [0]
    reached = {0}
    for u in queue:
        for v in adjacency[u]:
            if v not in reached:
                reached.add(v)
                queue.append(v)
    return len(queue)==n


def check():
    rows = json.loads(Path(__file__).with_name('pendant-pair-fixture.json').read_text())
    edges = [(u,v) for u,v,_ in rows]
    original = [c for _,_,c in rows]
    n = max(max(edge) for edge in edges)+1
    assert n==87 and len(edges)==130
    assert len({tuple(sorted(e)) for e in edges})==len(edges)
    assert all(u!=v for u,v in edges)
    assert [sum(v in e for e in edges) for v in range(n)]==[2]+[3]*(n-1)
    assert all(connected_after_deletion(edges,n,i) for i in range(len(edges)))
    # A cycle through 0 must use both 01 and 02.
    adj = defaultdict(list)
    for u,v in edges:
        if u and v:
            adj[u].append(v)
            adj[v].append(u)
    queue = [1]
    distance = {1:0}
    for u in queue:
        for v in adj[u]:
            if v not in distance:
                distance[v] = distance[u]+1
                queue.append(v)
    assert distance[2]+2 == 8
    constraints = named_constraints(edges)
    augmented = named_constraints(edges+[(0,n)])
    assert accepts_constraints(constraints,original)
    for pair in combinations(range(6),2):
        for r in range(6):
            assert repairs(augmented,original,r,pair) is None
    repaired = original.copy()
    repaired[:2] = [4,0]
    assert accepts_constraints(augmented,repaired+[1])
    # A different repair reaches an extendible coloring by two individually valid moves.
    intermediate = original.copy()
    assert rows[12]==[11,13,1] and rows[6]==[3,7,0]
    intermediate[12] = 3
    assert accepts_constraints(constraints,intermediate)
    intermediate[6] = 1
    assert accepts_constraints(constraints,intermediate)
    assert accepts_constraints(augmented,intermediate+[2])
    print('All 90 pair/pendant tests rejected on the bridgeless 87-vertex block.')
    print('Changing 01 to 4 and 02 to 0 permits pendant color 1.')
    print('Two successive single-edge changes, 11–13 to 3 then 3–7 to 1, permit color 2.')
    # Attach the fixed one-bridge end used in the full-problem reduction.
    lobe = [(n,n+1),(n,n+2),(n+1,n+2),(n+1,n+2)]
    completed = edges+[(0,n)]+lobe
    whole = named_constraints(completed)
    assert accepts_constraints(whole, intermediate+[2,3,4,0,1])
    assert [i for i in range(len(completed))
            if not connected_after_deletion(completed,n+3,i)] == [len(edges)]
    print('The 90-vertex cubic completion has exactly one bridge and a verified six-coloring.')
    return constraints, augmented, original


if __name__ == '__main__':
    check()
