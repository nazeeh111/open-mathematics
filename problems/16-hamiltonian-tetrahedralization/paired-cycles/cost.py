"""Linear-time decision on a valid, cyclically ordered bipyramid.

The input is promised to have the specified facets and strict pole views.
All arithmetic is exact. A return value of None means impossibility.
"""
from itertools import combinations
from nonagon import H, J, works
from realize import det


def sign(a):
    return (a>0)-(a<0)


def heights(v, plane):
    a,b,c=(v[i] for i in plane)
    return [sign(det(a,b,c,x)) for x in v]


def full_extra(v):
    """At most four outliers, so three of the first seven sites are planar."""
    n=len(v)
    for triple in combinations(range(7),3):
        h=heights(v,triple)
        out=[i for i,x in enumerate(h) if x]
        if len(out)==2:
            i,j=out
            if (i-j)%3==0 and h[i]*h[j]<0:
                return True
        if len(out)>4:
            continue
        for i in out:
            if all((j-i)%n<4 and h[j]==h[i]*(-1)**((j-i)%n) for j in out):
                return True
    return False


def partial_extra(v,marked):
    r=[]
    fixed=set()
    j=0
    for i in range(len(v)):
        r.append(j%3)
        if i in marked:
            j+=1
        else:
            fixed.update((i,(i+1)%len(v)))
    residues={r[i] for i in fixed}
    if len(residues)!=1:
        return False
    core=[i for i,x in enumerate(r) if x not in residues or i in fixed]
    h=heights(v,core[:3])
    return not any(h[i] for i in core) and max(h.count(1),h.count(-1))<=1


def cycle_cost(vertices,marked):
    """Minimum rim-cell count, allowing AB. Mark i denotes side i to i+1."""
    n=len(vertices)
    M=set(marked)
    assert n>=3 and M<=set(range(n))
    k=len(M)
    if k<=2:
        return 0
    if not any(heights(vertices,(0,1,2))):
        return None
    if n==k==4:
        return None
    if n==5 and k==4:
        vac,=set(range(5))-M
        return 2 if det(*(x for i,x in enumerate(vertices) if i!=(vac+3)%5)) else None
    if n==k==6:
        w={q:sign(det(*(vertices[j] for j in q))) for q in combinations(range(6),4)}
        return 3 if works(w,6,[H]) else 4 if works(w,6,[J]) else None
    cost=(2*k-2)//3
    if k>=6 and k%3==0:
        cost+=full_extra(vertices) if n==k else partial_extra(vertices,M)
    return cost


def span(a,b,v,marked):
    """Return a shortest pair of short arcs as three unwrapped indices."""
    n=len(v)
    M=set(marked)
    assert n>=3 and M<=set(range(n))
    if not M:
        return (0,1,2)
    right=max(M)+1
    pointer=1
    best=None
    for i in range(n):
        # Sweep the first short arc's last possible endpoint.
        pointer=max(pointer,i+1)
        while pointer+1<i+n and det(a,b,v[i],v[(pointer+1)%n])>0:
            pointer+=1
        end=max(right,i+2)
        middle=min(end-1,pointer)
        if (end<i+n and det(a,b,v[middle%n],v[end%n])>0
                and (best is None or end-i<best[2]-best[0])):
            best=i,middle,end
        if i in M:
            right=i+n+1
    return best
