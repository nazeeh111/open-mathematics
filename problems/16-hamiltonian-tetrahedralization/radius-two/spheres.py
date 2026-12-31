"""Exercise the abstract patch decompositions on small plane triangulations."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from subprocess import check_output
from functools import lru_cache

import sys
binary = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else "plantri"
counts=Counter()
widths=Counter()

def verify(row,vertex):
    graph={chr(97+i):set(v) for i,v in enumerate(row)}
    ring=row[ord(vertex)-97]
    red=set(graph)-set(ring)-{vertex}
    if not all(graph[r]&set(ring) for r in red):return
    counts['centers']+=1
    n=len(ring)
    assert n>=4
    opp={frozenset([a,b]):graph[a]&graph[b] for a in graph for b in graph[a]}
    assert all(len(v)==2 for v in opp.values())
    def near(a,b,d):
        pool=opp[frozenset([a,b])]
        assert d in pool
        other,=pool-{d}
        return other
    def span(i,j):
        return ''.join(ring[k%n]for k in range(i,j+1))
    def wheel(w,neighbors):
        assert graph[w]==set(neighbors)
        assert len(graph[w])==4
    @lru_cache(None)
    def X(r,arc):
        a,b=arc[0],arc[-1]
        assert a in graph[r] and b in graph[r] and r in red
        if len(arc)==1:return set()
        parts=[i for i,c in enumerate(arc[1:-1],1) if c in graph[r]]
        if len(arc)==2:
            assert near(a,b,vertex)==r
            return set()
        if parts:
            k=parts[0]
            if len(arc)==3:wheel(arc[1],(r,a,b,vertex))
            return X(r,arc[:k+1])|X(r,arc[k:])|{arc[k]}
        # The triangle crossing ar is determined by the vertex after
        # the ray to a in the wedge on the arc side.
        e=row[ord(a)-97]
        start=e.index(vertex)
        direction=1 if e[(start+1)%len(e)]==arc[1]else -1
        assert e[(start+direction)%len(e)]==arc[1]
        y=e[(e.index(r)-direction)%len(e)]
        assert y in red and r in graph[y] and a in graph[y]
        idx=max(i for i,z in enumerate(arc)if z in graph[y])
        left=X(y,arc[:idx+1])
        right,v,c=Y(y,r,arc[idx:])
        if not idx:
            assert v and c!=a
            counts['zero left']+=1
        return (left|right|{y})|({arc[idx]} if 0<idx<len(arc)-1 else set())
    @lru_cache(None)
    def Y(y,z,arc):
        a,b=arc[0],arc[-1]
        assert y in red and z in red and y in graph[z]
        assert graph[y]&set(arc[1:-1])==set() and a in graph[y]
        assert graph[z]&set(arc[1:-1])==set() and b in graph[z]
        if len(arc)==1:return set(),None,None
        e=row[ord(y)-97]
        # The side y,z across the arc has an incident neighbor of y
        # immediately toward a, with no intermediate green neighbors.
        # Locate the order geometrically by orientation of the face
        # yab in the ribbon when a is a rim neighbor.
        cycle=row[ord(a)-97]
        sign=1 if cycle[(cycle.index(vertex)+1)%len(cycle)]==arc[1]else -1
        def inside(actor,start,stop):
            nbr=row[ord(actor)-97]
            i=nbr.index(start)
            items=[]
            while nbr[(i-sign)%len(nbr)]!=stop:
                i=(i-sign)%len(nbr)
                items.append(nbr[i])
            return set(items)
        assert inside(y,z,a)<=red and inside(z,b,y)<=red
        v=e[(e.index(z)-sign)%len(e)]
        assert v in red and v!=z and v!=y,(row,vertex,y,z,arc,v,e)
        i=min(k for k,u in enumerate(arc)if u in graph[v])
        j=max(k for k,u in enumerate(arc)if u in graph[v])
        li,x,d=Y(y,v,arc[:i+1])
        mi=X(v,arc[i:j+1])
        ri,w,c=Y(v,z,arc[j:])
        if i==0 and j+1==len(arc)and len(arc)==2:
            wheel(v,(y,z,a,b));counts['ear wheel']+=1
        if i==j==0 and c==a:
            wheel(v,(y,z,a,w));counts['second wheel']+=1
        return (li|mi|ri|{v}|({arc[i],arc[j]}&set(arc[1:-1]))),v,arc[i]
    for j in range(n):
        arc=span(j,j+n-1)
        a,b=arc[0],arc[-1]
        r=near(a,b,vertex)
        assert r in red
        assert X(r,arc)==set(graph)-{r,a,b,vertex},(row,vertex,arc,r,X(r,arc),set(graph)-{r,a,b,vertex},red)
        counts['root X']+=1
    found=False
    for j in range(n):
        a,b,c=span(j,j+2)
        if len(graph[b])==4:
            r=near(a,b,vertex)
            wheel(b,(a,c,r,vertex))
            assert X(r,span(j+2,j+n))==set(graph)-{a,b,c,r,vertex}
            found=True;counts['green wheel apex']+=1
        u=near(a,b,vertex)
        if len(graph[u])==4 and len(red&graph[u])==2:
            y=near(a,u,b)
            z=near(b,u,a)
            assert y in red and z in red and y in graph[z]
            arc=span(j+1,j+n)[::-1]
            i=max(k for k,t in enumerate(arc)if t in graph[y])
            l=min(k for k,t in enumerate(arc)if t in graph[z])
            assert i<=l
            # Use the reversed arc (z to y) for the mirror check too.
            inside=X(y,arc[:i+1])|Y(y,z,arc[i:l+1])[0]|X(z,arc[l:])
            assert inside|{a,b,u,vertex,arc[i],arc[l],y,z}==set(graph)
            counts['red ear apex']+=1;found=True
    assert found
if __name__=='__main__':
    for order in range(6,14):
        for line in check_output([str(binary),'-c4a',str(order)]).decode().splitlines():
            m,v=line.split()
            row=v.split(',')
            counts['spheres']+=1
            for i in range(int(m)):verify(row,chr(97+i))
        print(order,dict(counts),flush=True)
