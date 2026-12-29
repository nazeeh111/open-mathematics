"""Sharp six-site certificate, standard library only.

Run with python3 -B six.py and assertions enabled. Vol is six times
signed volume. Checking the proposed lower hull uses exact barycentric
numerators of the remaining sites at every nonzero candidate cell.
"""
from itertools import combinations

P=[(0, 0, 2), (2, 1, 0), (-2, 1, 0), (-2, -1, 0), (2, -1, 0), (0, 0, -2), (3, 0, -1), (3, 0, 1)]
M=[(0,1,2,5),(0,2,3,5),(0,3,4,5),(0,1,4,5),(1,4,5,6),(0,1,4,7),(1,4,6,7)]

H=(-1,0,0,0,0,-1,1,1)
V=tuple(range(8))


def vol(P,t):
    a,b,c,d=(P[i] for i in t)
    i,j,k=(x-y for x,y in zip(b,a))
    m,n,o=(x-y for x,y in zip(c,a))
    r,s,z=(x-y for x,y in zip(d,a))
    return i*(n*z-s*o)+j*(o*r-z*m)+k*(m*s-r*n)


def check_support(P,h,t):
    v=vol(P,t)
    assert v
    for j in range(len(P)):
        if j not in t:
            y=sum(h[u]*vol(P,t[:i]+(j,)+t[i+1:]) for i,u in enumerate(t))
            if (v*h[j]-y)*v<=0:return False
    return True


def supporting(t):
    values=[vol(P,t+(v,)) for v in V if v not in t]
    return max(values)<0 or min(values)>0


def pass_arc(u,v,arc):
    if not arc:
        return True
    for w in arc:
        signs=[vol(P,(u,v,w,t)) for t in arc]
        if min(signs)==0 or max(signs)==0:
            return True
    return False


def failures(C):
    for i,j in combinations(range(len(C)),2):
        for arc in C[i+1:j], C[j+1:]+C[:i]:
            if not pass_arc(C[i],C[j],arc):
                yield C[i],C[j],arc


def check():
    facets=[t for t in combinations(V,3) if supporting(t)]
    assert len(facets)==12 and set().union(*facets)==set(V)
    edges={e for f in facets for e in combinations(f,2)}
    assert {(0,7)}|{(i,i+1) for i in range(7)}<=edges
    assert {t for t in combinations(V,3) if set(combinations(t,2))<=edges}==set(facets)
    assert list(failures(V))==[(0,5,(1,2,3,4)),(1,4,(5,6,7,0))]
    failed={k:[p for p in combinations(V,k) if list(failures(p))] for k in (5,6)}
    assert failed=={5:[],6:[(0,1,2,3,4,5),(0,1,4,5,6,7)]}
    assert {t for t in combinations(V,4) if vol(P,t) and check_support(P,H,t)}==set(M)
    assert sum(abs(vol(P,t)) for t in M)==sum(abs(vol(P,(*f,0))) for f in facets)==84
    for u,v,arc in failures(V):
        assert set().union(*(set(t)-{u,v} for t in M if {u,v}<=set(t)))==set(arc)
    print('Twelve strict facets, no separating triangle, specified equator.')
    print('No failing five-set. Failing six-sets',failed[6])
    print('Seven lower tetrahedra. Both 05 and 14 fail the link test.')


if __name__=='__main__':
    check()
