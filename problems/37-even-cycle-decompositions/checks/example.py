#!/usr/bin/env python3
"""Construct or independently check the 85-vertex example, using only Python."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys

FILE = Path(__file__).resolve().parent / "data" / "example.json"
def require(condition, message):
    if not condition:
        raise ValueError(message)

def edge(i,j):
    return (i,j) if i<j else (j,i)

def trail(vertices):
    return [edge(i,j) for i,j in zip(vertices,vertices[1:])]

def ring(vertices):
    return trail(vertices+[vertices[0]])

def base():
    outer = [edge(i,(i+1)%5) for i in range(5)]
    inner = [edge(i+5,(i+2)%5+5) for i in range(5)]
    return outer+inner+[(i,i+5) for i in range(5)]

def build():
    m = base()
    # At each node the forward ring edge gets the mixed incidence.
    ports = (0,3,3,4,5,6)
    rotations = {v:(v,v//5*5+(v-(1 if v<5 else 2))%5,10+v%5)
                 for v in range(10)}
    local = {edge(i,j) for i in range(3) for j in range(3,7)}-{(0,3)}
    graph = []
    for v in range(10):
        graph += [(7*v+x,7*v+y) for x,y in sorted(local)]
        graph += [(7*v+x,70+rotations[v][k//2]) for k,x in enumerate(ports)]
    cover = [list(range(5))] + [[i,(i+1)%5,(i+1)%5+5,(i+3)%5+5,i+5]
                                for i in range(5)]
    indexed = [[m.index(x) for x in ring(c)] for c in cover]
    uses = [[j for j,seq in enumerate(indexed) if e in seq] for e in range(15)]
    require(all(len(c)==2 for c in uses),"base cover")
    for switches in range(1<<10):
        assignments = {}
        parity = [0]*6
        for v in range(10):
            for i,e in enumerate(rotations[v]):
                for k,j in enumerate(uses[e]):
                    port = 2*i + (k ^ ((switches>>v)&1 if not i else 0))
                    assignments[v,e,j] = port
                    parity[j] ^= int(ports[port]>=3)
        if not any(parity):
            break
    else:
        raise ValueError("no parity choices")
    def paths(s,t,available):
        if s==t:
            yield [s]
            return
        def extend(seq):
            if seq[-1]==t:
                yield seq
                return
            for u in range(7):
                if u not in seq and edge(seq[-1],u) in available:
                    yield from extend(seq+[u])
        yield from extend([s])
    def choose(tasks,unused,sol):
        if not tasks:
            yield sol, unused
            return
        j,s,t = tasks[0]
        for path in paths(s,t,unused):
            yield from choose(tasks[1:],unused-set(trail(path)),sol+[(j,path)])
    routes = {}
    cycles = []
    for v in range(10):
        turns = []
        for j,c in enumerate(cover):
            if v in c:
                i = c.index(v)
                s,t = (ports[assignments[v,indexed[j][a],j]] for a in (i-1,i))
                turns.append((j,s,t))
        sol,unused = next(choose(turns,local,[]))
        for j,path in sol:
            routes[v,j] = [7*v+x for x in path]
        while unused:
            a,b = min(unused)
            path = next(paths(a,b,unused-{(a,b)}))
            cycles.append([7*v+x for x in path])
            unused = unused-set(ring(path))
    for j,c in enumerate(cover):
        cycle = []
        for i,v in enumerate(c):
            cycle += routes[v,j]+[70+indexed[j][i]]
        cycles.append(cycle)
    print(json.dumps(dict(order=85,edges=sorted(graph),cycles=cycles),separators=(',',':')))

def neighbors(n,edges):
    adj = [0]*n
    for x,y in edges:
        require(0<=x<y<n,"edge endpoints")
        adj[x] |= 1<<y
        adj[y] |= 1<<x
    return adj

def component(adj,start,allowed):
    todo=1<<start
    seen=0
    while todo:
        bit=todo&-todo
        seen |= bit
        todo |= adj[bit.bit_length()-1] & allowed
        todo &= ~seen
    return seen

def check_cuts(adj,edges):
    # Each side of a nontrivial cut of size at most four must contain an
    # edge. Connect every disjoint pair of internal edges by five units
    # of flow between their endpoint sets. Use symmetric unit capacities.
    pairs=0
    for f,g in combinations(edges,2):
        if set(f)&set(g):
            continue
        pairs+=1
        ends=(1<<g[0]) | (1<<g[1])
        # down stores arcs of zero remaining capacity; a reverse arc can
        # have capacity two, detected by membership of its opposite in down.
        down=[0]*len(adj)
        for _ in range(5):
            queue=list(f)
            seen=(1<<f[0]) | (1<<f[1])
            pred=[-1]*len(adj)
            found=-1
            for v in queue:
                todo=adj[v] & ~down[v] & ~seen
                while todo:
                    bit=todo&-todo
                    todo -= bit
                    w=bit.bit_length()-1
                    seen |= bit
                    pred[w]=v
                    if ends&bit:
                        found=w
                        break
                    queue.append(w)
                if found>=0:
                    break
            require(found>=0,("small cut",f,g))
            v=found
            while pred[v]>=0:
                w=pred[v]
                if (down[v]>>w)&1:
                    down[v] ^= 1<<w
                else:
                    down[w] |= 1<<v
                v=w
    return pairs

def check():
    data=json.loads(FILE.read_text())
    n=data['order']
    require(n==85,"order")
    edges=[tuple(x) for x in data["edges"]]
    require(len(set(edges))==len(edges)==170,"edge list")
    adj=neighbors(n,edges)
    require(all(x.bit_count()==4 for x in adj),"quartic")
    require(all(not (adj[x]&adj[y]) for x,y in edges),"triangle")
    full=(1<<n)-1
    tests=0
    for r in range(3):
        for removed in combinations(range(n),r):
            keep=full ^ sum(1<<x for x in removed)
            start=(keep&-keep).bit_length()-1
            require(component(adj,start,keep)==keep,("separation",removed))
            tests+=1
    # Reconstruct the cubic base from incidence counts alone.
    contracted=[]
    for i in range(70,85):
        counts=Counter(j//7 for j in range(70) if (adj[i]>>j)&1)
        require(sorted(counts.values())==[2,2],"connector")
        contracted.append(tuple(sorted(counts)))
    require(contracted==base(),"unexpected base")
    for i in range(10):
        vertices=range(7*i,7*i+7)
        require(all(x//7==y//7 for x,y in edges if y<70),"external edge")
        actual={(x%7,y%7) for x,y in edges if x in vertices and y in vertices}
        wanted={(x,y) for x in (0,1,2) for y in (3,4,5,6) if (x,y)!=(0,3)}
        require(actual==wanted,"piece")
    matching=0
    for choice in combinations(contracted,5):
        if len(set(x for t in choice for x in t))<10:
            continue
        matching+=1
        rest=neighbors(10,set(contracted)-set(choice))
        require(component(rest,0,1023).bit_count()==5,"even two-factor")
    require(matching==6,"matching count")
    used=[]
    for cycle in data['cycles']:
        require(len(cycle)>=4 and not len(cycle)%2 and len(set(cycle))==len(cycle),
                ("not a simple even cycle",cycle))
        used.extend(ring(cycle))
    require(Counter(used)==Counter(edges),"not an edge partition")
    pairs=check_cuts(adj,edges)
    print(n,"vertices,",len(edges),"edges, simple, triangle-free, quartic")
    print(tests,"vertex-deletion tests,",pairs,"edge-pair flow tests")
    print(matching,"perfect matchings of the base, each leaves two pentagons")
    print("cycle lengths",sorted(map(len,data["cycles"])))

if __name__=='__main__':
    if sys.argv[1:]==['--make']:
        build()
    elif not sys.argv[1:]:
        check()
    else:
        raise SystemExit('usage: python3 example.py [--make]')
