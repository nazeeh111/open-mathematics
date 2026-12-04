"""Exact path-forest signatures of a two-row ladder with four labeled ports."""
from itertools import combinations
from collections import Counter


def signature(vertices, edges, ports):
    """Return the port partition; each isolated port in the partition has one free path end."""
    parent = list(range(vertices))
    def root(v):
        while parent[v] != v:
            v = parent[v]
        return v
    degrees = [0] * vertices
    for a,b in edges:
        x,y = root(a),root(b)
        if x==y:
            return None
        parent[y]=x
        degrees[a]+=1
        degrees[b]+=1
    blocks={root(v):[] for v in range(vertices)}
    for port,node in ports.items():
        degrees[node]+=1
        blocks[root(node)].append(port)
    if max(degrees)>2 or sum(2-d for d in degrees)>2 or not all(blocks.values()):
        return None
    return tuple(sorted(tuple(sorted(b)) for b in blocks.values()))


def brute(n):
    edges=[(2*j,2*j+1) for j in range(n)]
    edges.extend((v,v+2) for v in range(2*n-2))
    ends=(0,1,2*n-2,2*n-1)
    ans=set()
    for k in range(len(edges)+1):
        for chosen in combinations(edges,k):
            for m in range(16):
                s=signature(2*n,chosen,{i:v for i,v in enumerate(ends) if m>>i&1})
                if s is not None:
                    ans.add(s)
    return ans


def concatenate(s,t):
    """Join right ports of s to the matching left ports of t."""
    owner1={p:i for i,block in enumerate(s) for p in block}
    owner2={p:len(s)+i for i,block in enumerate(t) for p in block}
    if any((i+2 in owner1)!=(i in owner2) for i in range(2)):
        return None
    edges=[(owner1[i+2],owner2[i]) for i in range(2) if i in owner2]
    ports={p:v for p,v in owner1.items() if p<2}
    ports.update({p:v for p,v in owner2.items() if p>=2})
    return signature(len(s)+len(t),edges,ports)


def advance(states,column):
    return {s for p in states for q in column if (s:=concatenate(p,q)) is not None}


if __name__=='__main__':
    col=brute(1)
    rows=[col]
    for k in range(2,9):
        rows.append(advance(rows[-1],col))
        if k<=4:
            assert rows[-1]==brute(k)
    for i,s in enumerate(rows,1):
        print(i,len(s), dict(sorted(Counter(sum(len(b)==1 for b in a) for a in s).items())))
    assert rows[0] != rows[2] and rows[1] != rows[3]
    assert rows[2] == rows[4] and rows[2] != rows[3]
    limited = {((0,),), ((1,),), ((0,), (1,)), ((0, 1),)}
    for states in rows[:4]:
        assert {s for s in states if all(p<2 for b in s for p in b)} == limited
    print('period two from 3; one-sided profiles constant from 1')
