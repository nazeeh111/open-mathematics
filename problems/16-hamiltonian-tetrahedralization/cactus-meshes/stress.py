"""Audit the construction with long facets and arbitrary starting cells.

The second family inserts a three-sector ring into a cyclic host whose
input mesh has two interior edges on one triangle. All starts, both
orientations and the open and closed versions are tested.
"""
from collections import Counter
from itertools import combinations
from cactus import Chamber, solve, extract, key, attach
from examples import newpoint, attach_wings, point
from audit import Audit


def giant(L):
    # Facet A,X0,...,Xr-1 has L vertices. X coordinates lie on z=x.
    r=L-1
    k=(r-1)**2+1
    sites=[(k-j*j,j,k-j*j,1) for j in range(1-r,r,2)]
    pts=[(0,0,0,1),(0,0,8*k*k,1)]+sites+[(-2*k,r-1,1,1),(-2*k,1-r,1,1)]
    n=len(pts)
    P=dict(enumerate(pts))
    R=list(range(2,n))
    cells=[key(0,1,i,j) for i,j in zip(R,R[1:]+R[:1])]
    return P,cells,R


def test(L):
    P,T,R=giant(L)
    A=Audit(P)
    A.mesh(T)
    assert sorted(len(f)for f in A.facets if len(f)>3)==[L],(L,A.facets)
    c,e,I=extract(T)
    root,=I.values()
    X,Y=2,R[-1]
    f=key(0,X,Y)
    g=key(1,X,Y)
    operations=Counter()
    Q=Chamber(P,root,operations)
    result=Q.whole(0,1,Q.orient((0,1),X,Y))
    shell=A.mesh(result,path=True)
    assert f in shell and g in shell and set(f)<set(result[0]) and set(g)<set(result[-1])
    assert len(result)<=2*len(P)-8
    assert operations["flat corner"]==L-3
    K,cycle,events=solve(P,T)
    assert cycle
    A.mesh(K,cycle=True)
    assert len(K)<=2*len(P)-7
    print('Large facet',L,len(P),'vertices',len(result),'whole passage',dict(operations))
    return A.pairs


def bridge(L):
    from copy import deepcopy
    P0,T0,R=giant(L)
    x,y=R[0],R[-1]
    F=key(0,x,y)
    branches=Counter()
    tests=0
    checked=0
    for seq in combinations(list(combinations(F,2)),2):
        P=deepcopy(P0)
        T=T0.copy()
        tip=newpoint(P,T,[F])
        T.append(key(tip,*F))
        host=attach_wings(P,T,F,tip,seq)
        A=Audit(P)
        A.mesh(T)
        root,=extract(T0)[2].values()
        incoming=Chamber(P,root,branches)
        out=attach(P,host,False,F,incoming,branches)
        A.mesh(out,path=True)
        assert out[0]==host[0] and out[-1]==host[-1]
        assert len(out)<=len(host)+2*(len(P0)-3)
        tests+=1
        for start in [None]+T:
            order,closed,events=solve(P,T,start)
            if start is None:assert closed
            A.mesh(order,path=True,cycle=closed)
            tests+=1
        checked+=A.pairs
    assert branches['boundary cone']==1 and branches['strict junction']==2
    print('Bridge',L, tests,'orders',dict(branches))
    return checked


def join(flat,pivot):
    P={i:point(s) for i,s in enumerate([(0,0,-3),(0,0,3),(2,0,0),
                                    (1,2,0),(-1,2,0),(-2,0,0),(0,-2,0)])}
    H=[key(p,2,i,i+1) for p in (0,1) for i in (range(3,6) if p==0 else range(5,2,-1))]
    assert len(H)==6
    Audit(P).mesh(H,cycle=True)
    try:extract(H)
    except AssertionError: pass
    else: raise AssertionError("the host has two interior edges in the same triangle")
    face=key(0,3,4)
    T=H.copy()
    if flat:
        assert pivot==4
        L=20
        P[7]=tuple(L*(u+v)-w for u,v,w in zip(P[0],P[3],P[2]))
    else:
        assert newpoint(P,T,[face])==7
    T.append(key(*face,7))
    A=Audit(P)
    A.mesh(T)
    assert frozenset((0,2,3,7)) in A.facets if flat else all(len(f)==3 for f in A.facets)
    x,y=sorted(set(face)-{pivot})
    assert newpoint(P,T,[key(pivot,7,x),key(pivot,7,y)])==8
    T.extend([key(pivot,7,x,8),key(pivot,7,y,8)])
    parts,edges,index=extract(T[-3:])
    root,=index.values()
    visits=Counter()
    inc=Chamber(P,root,visits)
    A=Audit(P)
    A.mesh(T)
    for reverse in [False,True]:
        H=H[::-1]
        for start in range(6):
            seq=H[start:]+H[:start]
            for closed in [False,True]:
                pos=seq.index(key(2,*face))
                out=attach(P,seq,closed,face,inc,visits)
                assert out[:pos]==seq[:pos]
                assert out[len(out)-(5-pos):]==seq[pos+1:]
                assert len(out)<=10
                A.mesh(out,path=True,cycle=closed)
    print('Host', 'flat' if flat else 'strict','pole',pivot,'24 orders',dict(visits),A.pairs,'pairs')
    if flat:assert visits['flat junction']==24
    if not flat and pivot==4:assert visits['boundary cone']==20
    if not flat and pivot!=4:assert visits['strict junction']==24
    return A.pairs

if __name__=='__main__':
    n=sum(test(i) for i in range(4,18))
    n+=sum(bridge(i)for i in (5,7,10,13))
    print('Pair checks',n)

    print("Total noncactus-host pair checks",sum(join(f,p)for f,p in [(False,0),(False,3),(False,4),(True,4)]))
