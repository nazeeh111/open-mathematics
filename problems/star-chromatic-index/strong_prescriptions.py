"""Perform two localized transpositions near each strongly colored terminal."""
from rare_color_tree import adjacency, paths_from, check_exterior
from spare_surgery import edge_layers
from pilot import accepts_constraints, named_constraints


def prescribe(edges, old, requests):
    """requests maps each terminal to (pendant color, forbidden old flank colors)."""
    check_exterior(edges,old)
    record=list(old)
    adj=adjacency(edges)
    for x,(p,forbid) in requests.items():
        if len(adj[x])>2 or p not in range(6) or not set(forbid)<=set(range(6)) or len(forbid)>2:
            raise ValueError("Invalid terminal or color prescription")
        _,dist=paths_from(adj,[x])
        if any(y!=x and dist.get(y,19)<19 for y in requests):
            raise ValueError("Terminals too close")
        layer=edge_layers(edges,x)
        ball=[i for i,k in layer.items() if k<=10]
        # Strongness is equivalent to distinct colors among the incident
        # edges and their neighbors at either endpoint of each middle edge.
        local=adjacency([edges[i] for i in ball])
        for i in ball:
            a,b=edges[i]
            ids={ball[j] for _,j in local[a]+local[b]}
            if len(ids)!=len({old[j] for j in ids}):
                raise ValueError("Terminal neighborhood is not strongly colored")
        arms={record[i] for _,i in adj[x]}
        forbidden={p}|set(forbid)
        sources=sorted(arms & forbidden)
        targets=sorted(set(range(6))-arms-forbidden)
        swaps=list(zip(sources,targets))
        assert len(swaps)==len(sources)
        for j,(a,b) in enumerate(swaps):
            k=2+4*(len(swaps)-1-j)
            touched={i for i,d in layer.items() if d<=k and record[i] in (a,b)}
            for i in list(touched):
                for u in edges[i]:
                    touched.update(f for _,f in adj[u] if record[f] in (a,b))
            for i in touched:
                record[i]=b if record[i]==a else a
        assert forbidden.isdisjoint(record[i] for _,i in adj[x])
    nxt=max([*requests,*(u for edge in edges for u in edge)], default=-1)+1
    graph=edges+[(x,nxt+i) for i,x in enumerate(requests)]
    word=record+[p for p,_ in requests.values()]
    assert accepts_constraints(named_constraints(graph),word)
    return graph,word


def replay():
    from itertools import combinations
    # Two disjoint paths; color distance-two edges differently and cycle
    # through all six, so no color is globally absent or locally vacant.
    edges=[(base+i,base+i+1) for base in (0,100) for i in range(30)]
    old=[i%6 for i in range(30)]*2
    n=0
    for p in range(6):
        for pair in combinations(set(range(6))-{p},2):
            prescribe(edges,old,{15:(p,pair),115:(p,pair)})
            n+=1
    print(n,"two-site prescriptions verified")


if __name__=='__main__':
    replay()
