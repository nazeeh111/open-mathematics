"""Complete the order-eleven five-direction test."""
import json
from pathlib import Path
from nine_vertices import check, deficient, quartic
from ten_candidates import expand, representatives as ten


def neighbors(edges, n):
    adj = [set() for _ in range(n)]
    for a,b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return adj


def low_degree(n, previous, smaller):
    """Generate the maximal connected profiles with a degree-one or two vertex."""
    z = n-1
    for edges in previous:
        adj = neighbors(edges,z)
        low = [i for i,a in enumerate(adj) if len(a)<4]
        if not low or (len(low)==1 and len(adj[low[0]])==2):
            # Subdivide a regular edge, or an edge incident to the sole degree-two vertex.
            for u,v in edges:
                if low and low[0] not in (u,v):
                    continue
                yield [e for e in edges if e!=(u,v)] + [(u,z),(v,z)]
            if low:
                yield edges + [(low[0],z)]
        if len(low)==2 and low[1] in adj[low[0]] and len(adj[low[0]])==len(adj[low[1]]) in (2,3):
            yield edges + [(low[0],z),(low[1],z)]
    for edges in smaller:
        adj = neighbors(edges,n-2)
        low = [i for i,a in enumerate(adj) if len(a)<4]
        if len(low)==1 and len(adj[low[0]])==2:
            yield edges + [(low[0],z-1),(low[0],z),(z-1,z)]


def candidates():
    nine = [g['edges'] for g in quartic(9)[0]+deficient(9)[0]]
    eight = [g['edges'] for g in deficient(8)[0]]
    high = ten()
    low = list(low_degree(10,nine,eight))
    previous = high + low
    # The quartic case is covered separately. Here only expand adjacent deficient pairs.
    yield from expand(11, [], previous, [(3,0),(3,1),(3,2)])
    yield from low_degree(11,previous,nine)


if __name__ == '__main__':
    graphs = list(candidates())
    records = Path(__file__).with_name('eleven-deficient-points.jsonl').read_text().splitlines()
    assert len(records)==len(graphs)==3588
    for edges, record in zip(graphs, records):
        points = json.loads(record)
        assert len(points)==11
        check(points,edges)
    print(f'Verified {len(graphs)} deficient constructions including repetitions.')
