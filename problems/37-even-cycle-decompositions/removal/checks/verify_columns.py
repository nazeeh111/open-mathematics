#!/usr/bin/env python3
"""Read a graph, a cycle, and a full partition without importing the generator."""
from collections import Counter
from itertools import combinations, permutations, product
from math import isqrt
import json
import sys


def need(ok,why):
    if not ok:
        raise ValueError(why)


def link(a,b):
    return frozenset((a,b))


def cycle(seq):
    need(len(seq)>=4 and not len(seq)%2,"length")
    need(len(seq)==len(set(seq)),"repeated vertex")
    return {link(x,seq[j-1]) for j,x in enumerate(seq)}


def unit_paths(adj,starts,ends,k):
    """Send k units between sets with undirected unit capacities."""
    # The net on an undirected edge is 0 or a single oriented arc.
    arcs=set()
    for _ in range(k):
        prev={i:None for i in starts}
        todo=list(starts)
        for i in todo:
            if i in ends:
                break
            for j in adj[i]:
                if j not in prev and (i,j) not in arcs:
                    prev[j]=i
                    todo.append(j)
        else:
            raise ValueError((starts,ends,k,"failed flow"))
        while prev[i] is not None:
            j=prev[i]
            if (i,j) in arcs:
                arcs.remove((i,j))
            else:
                arcs.add((j,i))
            i=j


def check_graph(vertices,edges,atom=False):
    A={v:set() for v in vertices}
    for e in edges:
        need(len(e)==2 and e<=vertices,"bad edge")
        u,v=e
        A[u].add(v)
        A[v].add(u)
    need(all(len(s)==4 for s in A.values()),"quartic")
    for i,j in combinations(A,2):
        c=A[i]&A[j]
        need(not c or j not in A[i],"triangle")
        need(len(c)<2,"square")
    for v in vertices-{0}:
        unit_paths(A,{0},{v},4)
    if not atom:
        return
    # A four-edge cut has connected shores. A nontrivial one has an
    # edge {0,h} and some disjoint edge on the other side.
    for h in A[0]:
        for e in edges:
            if not (e & {0,h}):
                unit_paths(A,{0,h},e,6)
    for k in (0,1,2):
        for missing in combinations(vertices,k):
            alive=vertices-set(missing)
            seen=[next(iter(alive))]
            alive.remove(seen[0])
            for i in seen:
                for j in A[i]:
                    if j in alive:
                        alive.remove(j)
                        seen.append(j)
            need(not alive,("vertex cut",missing))


def check_projection():
    # Label the projected edges only by their columns.
    E={link(i,j) for i,j in combinations(range(5),2)}
    red={link(i,(i+1)%5) for i in range(5)}
    alt=set()
    for k in (3,4,5):
        for s in permutations(range(5),k):
            es=[link(s[t-1],s[t]) for t in range(k)]
            if all((e in red)!=(es[t-1] in red) for t,e in enumerate(es)):
                alt.add(frozenset(es))
    need(len(alt)==5 and {len(a) for a in alt}=={4},"projected cycles")

    def search(rest):
        if not rest:
            return True
        first=next(iter(rest))
        return any(search(rest-a) for a in alt if first in a and a<=rest)
    need(not search(E),"alternating partition")
    # Independently pair each red incidence with a blue incidence.
    trials=0
    for order in product((0,1),repeat=5):
        edges=list(E)
        adj=[[] for _ in E]
        for v,t in enumerate(order):
            a=[i for i,e in enumerate(edges) if v in e and e in red]
            b=[i for i,e in enumerate(edges) if v in e and e not in red]
            for i,j in zip(a,b[::-1] if t else b):
                adj[i].append(j)
                adj[j].append(i)
        parts=[]
        left=set(range(10))
        while left:
            group=[left.pop()]
            for i in group:
                for j in adj[i]:
                    if j in left:
                        left.remove(j)
                        group.append(j)
            d=Counter(x for i in group for x in edges[i])
            parts.append(all(z==2 for z in d.values()))
        need(not all(parts),"successful transitions")
        trials+=1
    need(trials==32,"pairing count")


def audit(obj):
    p=obj["p"]
    need(p>=13 and all(p%d for d in range(2,isqrt(p)+1)),"p")
    width=2*p+1
    size=10*p+11
    need(size==obj["order"],"order")
    V=set(range(size))
    old=set(range(5*width))
    new=V-old
    E={frozenset(e) for e in obj["edges"]}
    need(len(E)==len(obj["edges"])==2*size,"edge multiplicity")
    check_graph(V,E,True)
    C=cycle(obj["cycle"])
    need(set(obj["cycle"])==new and C<=E and len(C)==6,"specified cycle")
    allparts=Counter(e for c in obj["partition"] for e in cycle(c))
    need(allparts==Counter(E),"edge partition")
    R=E-C
    H={e for e in R if e<=old}
    zero={}
    for j in new:
        ends=frozenset(x for e in R if j in e for x in e if x!=j)
        need(len(ends)==2 and ends<=old and ends not in H,"suppression")
        H.add(ends)
        zero[j]=ends
    need(len(H)==2*len(old),"suppressed size")
    check_graph(old,H)
    columns=[{q for q in old if q//width==i} for i in range(5)]
    observed={e for e in H if not any(e<=z for z in columns)}
    expect=set()
    for j,col in enumerate(columns):
        for offset,step in [(0,1),(1,2)]:
            expect.add(link(j*width+offset,((j+step)%5)*width+offset))
        base=j*width
        inner={e for e in H if e<=col}
        marked=zero[len(old)+j]
        need(marked in inner and (len(inner)+1)%2==1,"unsigned column length")
        need(marked==link(base+p,base+p+1),"column subdivision")
        # Merge the two attachment vertices back into the missing point.
        vals=set()
        for e in inner:
            u,v=sorted(i-base for i in e)
            need(0<=u<=p<v<=2*p,"bipartition")
            diff=(v-p-1-max(0,u-1))%p
            need(diff in {0,1,4,6},"circulant incidence")
            if u<2:
                need((u==0)==(diff<2),"split")
            vals.add((max(0,u-1),diff))
        need(len(vals)==4*p==len(inner),"reconstructed core")
    need(observed==expect and zero[size-1]==link(0,width),"horizontal edges")
    t=5*width
    need(C==cycle([t+3,t+4,t,t+1,t+2,t+5]),"cyclic order")
    check_projection()
    print("p",p,"vertices",size,"edges",len(E),"decomposition",len(obj["partition"]),
          "cycles",dict(Counter(map(len,obj["partition"]))),"residual order",len(old),
          "alternating cycles 5, transitions 32, solutions 0")


if __name__=="__main__":
    audit(json.load(sys.stdin))
