"""Sample the two estimates on all old subsets and a family of generated orders.

Coordinates and all geometric predicates are integral. This deliberately does
not use the manuscript's generator or its volume/mesh verification code.
"""
from itertools import combinations, product
from functools import lru_cache
from collections import Counter

def minus(x,y):
    return tuple(a-b for a,b in zip(x,y))

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def cross(x,y):
    return tuple(x[k-2]*y[k-1]-x[k-1]*y[k-2] for k in range(3))

def runs(mask):
    return (mask & ~(mask<<1)).bit_count()

def check(points):
    all_v=frozenset(range(len(points)))

    @lru_cache(None)
    def plane(a,b,c):
        n=cross(minus(points[b],points[a]), minus(points[c],points[a]))
        return tuple(dot(n,minus(v,points[a])) for v in points)

    @lru_cache(None)
    def outside(S,face):
        q=plane(*face)
        lo=min(q[v] for v in S)
        hi=max(q[v] for v in S)
        if lo<0<hi or hi==lo:
            return None
        return frozenset(i for i in all_v-S if q[i]*(lo+hi)<0)

    facets=set()
    for f in combinations(all_v,3):
        if outside(all_v,f) is not None:
            q=plane(*f)
            facets.add(frozenset(i for i in all_v if q[i]==0))
    edges={u&v for u,v in combinations(facets,2) if len(u&v)==2}
    assert len(points)+len(facets)==len(edges)+2
    adj={v:set().union(*(e for e in edges if v in e))-{v} for v in all_v}

    def components(s):
        count=0
        while s:
            todo={next(iter(s))}
            while todo:
                s-=todo
                todo=set().union(*(adj[v] for v in todo))&s
            count+=1
        return count

    @lru_cache(None)
    def placements(S):
        if len(S)==4:
            a,b,c,d=S
            return {frozenset([S])} if plane(a,b,c)[d] else set()
        result=set()
        for v in S:
            old=S-{v}
            for prev in placements(old):
                new=set()
                for cell in prev:
                    for f in combinations(sorted(cell),3):
                        visible=outside(old,f)
                        if visible and v in visible:
                            new.add(frozenset((*f,v)))
                assert new
                result.add(prev|new)
        return result

    def paths(T):
        def extend(order,remaining):
            if not remaining:
                if sorted(order[0])<sorted(order[-1]):
                    yield order
                return
            for cell in remaining:
                if not order or len(cell&order[-1])==3:
                    yield from extend(order+[cell],remaining-{cell})
        yield from extend([],T)

    @lru_cache(None)
    def straddles(S,C):
        # Interior disjointness in 3D is certified by a weak separator.
        # The complete normal set includes both facet directions and
        # cross products of all pairs of edge directions.
        def directions():
            for poly in (S,C):
                for a,b,c in combinations(poly,3):
                    yield cross(minus(points[b],points[a]),minus(points[c],points[a]))
            for a,b in combinations(S,2):
                for c,d in combinations(C,2):
                    yield cross(minus(points[b],points[a]),minus(points[d],points[c]))
        for n in directions():
            if n==(0,0,0):
                continue
            a=[dot(n,points[v]) for v in S]
            b=[dot(n,points[v]) for v in C]
            if max(a)<=min(b) or max(b)<=min(a):
                return False
        return True

    # Check every full-dimensional old subset against the generated examples.
    subsets=[frozenset(t) for n in range(4,len(points)) for t in combinations(all_v,n)
             if placements(frozenset(t))]
    counts=Counter()
    for T in placements(all_v):
        orders=list(paths(T))
        if not orders:
            continue
        counts['mesh']+=1
        counts['order']+=len(orders)
        for S in subsets:
            m=components(all_v-S)
            new={c for c in T if c-S}
            c=sum(straddles(S,x) for x in new)
            def cost(covered):
                return min(runs(sum(1<<i for i,v in enumerate(H) if v in covered)) for H in orders)
            s0=cost(new)
            assert m<=s0+c
            counts['estimate2']+=1
            counts['tight2']+=int(m==s0+c)
            counts['disconnected']+=int(m>1)
            counts['positive-cost']+=int(m>s0)
            for R in placements(S):
                b=len(R-T)
                s=cost(T-R)
                assert m<=2*b+s+int(not R&T)
                counts['estimate1']+=1
                counts['tight1']+=int(m==2*b+s+int(not R&T))
    print('old hulls',len(subsets),'true edges',len(edges),dict(sorted(counts.items())))
    assert counts['order']>0 and counts['disconnected']>0


if __name__=='__main__':
    signs=list(product((-1,1),repeat=3))
    check(signs)
    tet=[u for u in signs if u[0]*u[1]*u[2]==1]
    check([tuple(f*x for x in u) for f in (11,-4) for u in tet])
    check([(x,y,z) for z in (-1,1) for x,y in [(0,0),(1,0),(0,1)]])
