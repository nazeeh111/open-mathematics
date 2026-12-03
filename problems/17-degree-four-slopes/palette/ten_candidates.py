"""Generate ten-vertex maximal candidates of minimum degree at least three."""
from itertools import combinations
from small_quartic_graphs import representatives as quartic, signatures, isomorphism_count
from maximal_deficient import connected, representatives as deficient


def expand(order, regular, maximal, profiles):
    new = order - 1
    buckets = {}

    def insert(edges):
        masks = [0]*order
        for i,j in edges:
            masks[i] |= 1<<j
            masks[j] |= 1<<i
        if not connected(masks):
            return
        marks = signatures(masks)
        group = buckets.setdefault(tuple(sorted(marks)), [])
        if not any(isomorphism_count(masks, old, marks, old_marks, first_only=True)
                   for old, old_marks in group):
            group.append((masks,marks))

    for graph in regular:
        edges = set(graph)
        for e,f in combinations(sorted(edges),2):
            ends = set(e+f)
            if len(ends)==4:
                insert((edges-{e,f}) | {(u,new) for u in ends})

    for graph in maximal:
        edges = set(graph)
        for degree, overlap in profiles:
            target_edges = 2*new - (overlap-1 if degree==4 else overlap)
            drop = len(edges)-target_edges
            if not 0<=drop<=2:
                continue
            for removed in combinations(sorted(edges),drop):
                base = edges-set(removed)
                adj = [set() for _ in range(new)]
                for i,j in base:
                    adj[i].add(j)
                    adj[j].add(i)
                for x,neighbors in enumerate(adj):
                    if len(neighbors)!=2*(degree-1)-overlap:
                        continue
                    common = {i for i in range(new) if i!=x and len(adj[i])==3}
                    if len(common)!=overlap or not common<=neighbors:
                        continue
                    if any(len(adj[i])!=4 for i in range(new) if i!=x and i not in common):
                        continue
                    for move in combinations(sorted(neighbors-common),degree-1-overlap):
                        shifted = {tuple(sorted((x,u))) for u in move}
                        insert((base-shifted) | {(u,new) for u in common.union(move,{x})})
    graphs = []
    for group in buckets.values():
        for masks,_ in group:
            graphs.append([(i,j) for j in range(order) for i in range(j) if masks[i]>>j&1])
    return graphs


def representatives():
    regular = [g['edges'] for g in quartic(9)[0]]
    maximal = regular + [g['edges'] for g in deficient(9)[0]]
    return expand(10, regular, maximal, [(4,2),(4,3),(3,0),(3,1),(3,2)])


if __name__ == '__main__':
    import json
    from pathlib import Path
    from nine_vertices import check

    graphs = representatives()
    records = Path(__file__).with_name('ten-points.jsonl').read_text().splitlines()
    assert len(graphs) == len(records) == 259
    assert sum(len(edges) == 20 for edges in graphs) == 59
    for edges, record in zip(graphs, records):
        points = json.loads(record)
        assert len(points) == 10
        check(points, edges)
    print('Verified all 59 quartic and 200 deficient candidates on ten vertices.')
