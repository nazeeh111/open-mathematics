"""Independent cut and rank checks on the 35-vertex example."""
from itertools import combinations
from collections import deque

def twelve(A,S,T):
    # Use each undirected edge as a pair of unit arcs. The residual
    # capacity of u -> v is positive unless that arc is currently used.
    used=set()
    for _ in range(12):
        pred={v:None for v in S}
        todo=deque(S)
        while todo:
            u=todo.popleft()
            if u in T:
                break
            for v in A[u]:
                if v not in pred and (u,v) not in used:
                    pred[v]=u
                    todo.append(v)
        else:
            raise ValueError(("cut",S,T,sorted(pred)))
        while pred[u] is not None:
            v=pred[u]
            if (u,v) in used:
                used.remove((u,v))
            else:
                used.add((v,u))
            u=v
    # Recheck the flow without referring to the searches.
    div=[0]*len(A)
    for u,v in used:
        assert v in A[u] and (v,u) not in used
        div[u]+=1
        div[v]-=1
    assert sum(div[u] for u in S)==12 and sum(div[u] for u in T)==-12
    assert all(not d or i in (S | T) for i,d in enumerate(div))

def verify():
    # Generate the two directed permutations separately.
    alt=[(i+d)%35 for i,d in enumerate([5,17,5,26,22]*7)]
    assert sorted(alt)==list(range(35))
    A=[{(v-1)%35,(v+1)%35,alt[v],alt.index(v)} for v in range(35)]
    assert all(len(a)==4 and i not in a for i,a in enumerate(A))
    cycles=[]
    def extend(path):
        v=path[-1]
        if len(path)>2 and path[0] in A[v]:
            assert len(path)==6
            if path[1]<path[-1]:
                cycles.append(frozenset(path))
        if len(path)==6:
            return
        for w in A[v]:
            if w>path[0] and w not in path:
                extend(path+[w])
    for i in range(35):
        extend([i])
    assert frozenset(range(6)) in cycles
    assert len(set(cycles))==len(cycles)
    tested=0
    for S,T in combinations(cycles,2):
        if S.isdisjoint(T):
            twelve(A,S,T)
            tested+=1
    print(len(cycles),"six-cycles and",tested,"flows of value twelve")

    # A vector with zero local images on the proposed sites has all
    # four incidence bits equal there. Propagate identifications and
    # vertex parity on the residual graph until no free bit remains.
    X={8,10,11,12,14,16,18,19,20,24,26,27}
    def edge(a,b): return (min(a,b), max(a,b))
    edges={edge(i,j) for i in range(35) for j in A[i]}
    zero={e for e in edges if e[0]<6}
    changed=True
    while changed:
        changed=False
        for i in range(6,35):
            star={edge(i,j) for j in A[i]}
            if (i in X and star & zero) or len(star-zero)==1:
                if star-zero:
                    zero.update(star)
                    changed=True
    rest=sorted(edges-zero)
    parent={e:e for e in rest}
    def root(e):
        while parent[e]!=e:
            e=parent[e]
        return e
    for i in X:
        free=[e for e in rest if i in e]
        for e in free[1:]:
            parent[root(e)]=root(free[0])
    roots=sorted(set(map(root,rest)))
    print(len(rest),"unresolved edges in",len(roots),"classes")
    assert len(roots)<=24
    masks=[0]*35
    for e in rest:
        for u in e:
            masks[u]^=1<<roots.index(root(e))
    def solve(assigned,ones):
        for m in masks:
            f=m & ~assigned
            r=(m & ones).bit_count() % 2
            if not f and r:
                return 0
            if f and not f & (f-1):
                return solve(assigned|f,ones | (f if r else 0))
        if assigned==(1<<len(roots))-1:
            return 1
        b=(~assigned)&(assigned+1)
        return solve(assigned|b,ones)+solve(assigned|b,ones|b)
    assert solve(0,0)==1
    print("zero kernel by incidence equalities and parity")
if __name__=="__main__":
    if not __debug__:
        raise ValueError("Run with assertion checks enabled")
    verify()
