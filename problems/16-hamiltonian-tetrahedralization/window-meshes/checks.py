"""Exact geometry checks for Windows and Pinches. Run with assertions enabled.

A sibling cactus-meshes directory supplies the separate mesh auditor and
elementary operations. An explicit path is accepted to audit a staged copy.
This tests specified families, not a recognizer for arbitrary inputs.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from pathlib import Path
import sys

assert __debug__ and len(sys.argv)<=2
sibling=Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parent.parent/'cactus-meshes'
assert (sibling/'audit.py').is_file(), "Pass the path to the companion cactus-meshes directory"
sys.path.insert(0,str(sibling))
from audit import Audit
from cactus import key,walk,ends,pairs,nodes,solve,extract,Chamber
from examples import attach_wings,grow

stats=Counter()


def verify(P,T,path=False,cycle=False,initial=False):
    Q=Audit({i:P[i] for i in sorted(nodes(T))})
    boundary=Q.mesh(T,path=path,cycle=cycle)
    stats['meshes']+=1
    stats['cell pairs']+=Q.pairs
    if initial:
        exposed={e for f in boundary for e in combinations(f,2)}
        for cell in T:
            assert len(set(combinations(cell,2))-exposed)<=2
        stats['supplied meshes']+=1
    return Q


def lift(x,y,h):
    """Homogeneous (x,y,1,h) at a site in the z=1 vertex figure."""
    d=lcm(*(F(a).denominator for a in (x,y,h)))
    return tuple(int(a*d) for a in (x,y,1,h))


def make(k,l,r=1,mode='reflex'):
    """p=0 is the projection vertex, u=1 and v=2 the window ends."""
    assert k>=2 and l>=2 and r>=1
    P={0:(0,0,0,1),1:lift(-1,0,2),2:lift(1,0,2)}
    pole=[]
    if mode in ('strict','central'):
        assert r==1
        ys=[F(-1,3),F(1,3)]
    elif mode=='double':
        assert r==2
        ys=[F(-1,2),F(0),F(1,2)]
    else:
        y0=0 if mode=='aligned' else F(1,8)
        ys=[y0+(F(1,2)-y0)*i/r for i in range(r+1)]
    for y in ys:
        pole.append(len(P))
        P[len(P)]=lift(0,y,2 if mode=='central' else 1+y*y/20)

    def arc(n,sign):
        seq=[1]
        for i in range(1,n):
            x=F(2*i-n,n)
            y=sign*(1-x*x)
            h=2+abs(y) if mode=='central' else 2
            if sign<0 and mode=='cofacial':
                y,h=0,2-(1-x*x)/8
            seq.append(len(P))
            P[len(P)]=lift(x,y,h)
        return seq+[2]

    A,B=arc(k,-1),arc(l,1)
    T=[key(0,p,a,b) for p,C in ((pole[0],A),(pole[-1],B)) for a,b in pairs(C)]
    T.extend(key(0,x,y,end) for x,y in pairs(pole) for end in (1,2))
    return P,T,pole,A,B


def cone_pair(apex,x,y,rim):
    return [[key(apex,p,a,b) for a,b in pairs(rim)] for p in (x,y)]


def opposed(k,l,r,mode):
    """Prescribed passage at a terminal sector too close to the outgoing window."""
    P,T,S,A,B=make(k,l,r,mode)
    old=verify(P,T,initial=True)
    left,right=cone_pair(1,0,S[-1],B[1:])
    H=left[::-1]+right
    ends(H,key(0,1,2),key(S[-1],1,2))
    verify(P,H,path=True)
    W=[key(a,b,1,2) for a,b in pairs(S)][::-1]
    low,high=cone_pair(1,0,S[0],A[1:])
    path=low+H+W+high[::-1]
    assert len(path)<=2*len(P)-8
    verify(P,path,path=True)
    for a,b in (pairs(A) if k==2 else [pairs(A)[1]]):
        f,g=key(0,a,b),key(S[0],a,b)
        assert frozenset(f) in old.facets and frozenset(g) in old.facets
        ends(path,f,g)
        stats['terminal pairs']+=1


def returns(k,l,r,mode,place):
    """Check every nested return, including flat and nonflat turns at the first two sides."""
    P,T,S,A,B=make(k,l,r,mode)
    q=S[0]
    tail=[]
    if place is not None:
        x,y=A[place:place+2]
        arc=grow(P,T,0,q,x,y,4)
        tail=[key(x,y,a,b) for a,b in pairs(arc)]
    verify(P,T,initial=True)
    if place==1:
        a=A[1]
        L,R=cone_pair(a,0,q,A[2:])
        first,second=key(a,0,1,2),key(a,q,1,2)
        path=[first]+L[::-1]+tail+R+[second]
    else:
        L,R=cone_pair(1,0,q,A[1:])
        path=L[::-1]+tail+R
    for j,(b,c) in enumerate(pairs(S)):
        path.append(key(1,2,b,c))
        U=key(0,1,2,c)
        walk(path)
        ends(path,key(0,1,2),key(c,1,2))
        assert len(path)<=2*len(nodes(path+[U]))-9
        verify(P,[U]+path,cycle=True)
        shell=[key(0,S[-1],x,y) for x,y in pairs(B)]
        shell.extend(key(0,x,y,v) for x,y in pairs(S[j+1:]) for v in (1,2))
        assert nodes(shell+[U]+path)==set(P)
        verify(P,shell+[U]+path)
        stats['nested returns']+=1


def printed():
    p,q,s,u,v,a,b=range(7)
    P=dict(enumerate(((0,0,0,1),(0,1,8,8),(0,1,2,2),(-1,0,1,2),
                      (1,0,1,2),(0,-1,1,2),(0,1,1,2))))
    T=[key(p,q,s,u),key(p,q,s,v),key(p,q,u,a),key(p,q,a,v),
       key(p,s,u,b),key(p,s,b,v)]
    old=verify(P,T,initial=True)
    for h in range(3):
        y=lambda i:F(P[i][h],P[i][-1])
        assert (y(u)+y(v))/2==y(p)/2+2*y(q)/3-y(s)/6
    path=[key(p,u,a,v),key(p,u,b,v),key(s,u,b,v),key(q,s,u,v),key(q,u,a,v)]
    assert nodes(path)==set(P)
    assert frozenset((p,u,a)) in old.facets and frozenset((q,u,a)) in old.facets
    verify(P,path,path=True)
    ends(path,key(p,u,a),key(q,u,a))
    print('Printed passage verified',len(P),'vertices',len(T),'old',len(path),'path')


def reductions():
    for mode,r in (('strict',1),('central',1),('double',2)):
        P,T,S,A,B=make(4,5,r,mode)
        verify(P,T,initial=True)
        reduced=[key(0,q,x,y) for q,D in ((S[0],A),(S[-1],B)) for x,y in pairs(D)]
        reduced += [key(0,q,1,2) for q in (S[0],S[-1])]
        if mode=='strict':
            reduced += [key(1,2,*S)]
        if mode=='double':
            reduced += [key(1,2,a,b) for a,b in pairs(S)]
        Q=verify(P,reduced)
        path,closed,_=solve(P,reduced)
        assert closed
        verify(P,path,cycle=True)
        print(mode,len(P),'vertices',len(T),'old',len(path),'cycle',
              sorted(len(f) for f in Q.facets if len(f)>3))


def equal_switch(k,l):
    """Strict junction then flat switch with an actual pair of host contacts."""
    P,T,S,A,B=make(k,l)
    q,s=S
    F0=key(q,s,1)
    t=len(P)
    # In the plane of qsv, through the other side of qs from v.
    for j in range(2,60):
        w=tuple((2**j)*(P[q][i]+P[s][i])-P[2][i] for i in range(4))
        if w[-1]<=0:
            continue
        P[t]=w
        try:
            Audit(P).mesh(T+[key(*F0,t)])
        except AssertionError:
            continue
        break
    else:
        raise AssertionError("could not insert flat tip")
    T.append(key(t,*F0))
    host=attach_wings(P,T,F0,t,[key(q,1),key(s,1)])
    verify(P,T,initial=True)
    one=[key(0,q,a,b) for a,b in pairs(A)]
    two=[key(0,s,a,b) for a,b in pairs(B)]
    result=([host[0],key(t,0,q,1)]+one+[key(0,t,2,q),key(0,t,2,s)]
            +two[::-1]+[key(t,0,s,1),host[-1]])
    assert nodes(result)==set(P) and len(result)<=len(host)+2*(len(P)-len(nodes(host)))
    verify(P,result,path=True)
    stats['equal switches']+=1


def cofacial(k):
    P,T,S,A,B=make(k,3,1,'cofacial')
    q,s=S
    old=verify(P,T,initial=True)
    assert sorted(len(f) for f in old.facets if len(f)>3)==[k+2]
    # k-1 private corners, then the inverse flip of a three-sector ring.
    K=[key(0,s,x,y) for x,y in pairs(B)]+[key(0,s,1,2),key(q,s,1,2)]
    K.extend(key(1,q,x,y) for x,y in pairs(A[1:]))
    verify(P,K)
    path,closed,_=solve(P,K)
    assert closed and nodes(path)==set(P)
    verify(P,path,cycle=True)
    print('cofacial',len(P),'vertices',len(T),'old',len(path),'cycle',[k+2])


def branching(flat):
    P,T,S,A,B=make(4,4,4)
    cycle=([key(0,S[0],x,y) for x,y in pairs(A)]
           +[key(0,x,y,2) for x,y in pairs(S)]
           +[key(0,S[-1],x,y) for x,y in pairs(B)][::-1]
           +[key(0,x,y,1) for x,y in pairs(S)][::-1])
    walk(cycle,True)
    assert set(cycle)==set(T)
    replaced={}
    for q,C in ((S[0],A),(S[-1],B)):
        for j in (1,2):
            x,y=C[j:j+2]
            shared=key(0,q,x,y)
            rim=grow(P,T,0,q,x,y,4,flat and q==S[-1] and j==2)
            K=[shared]+[key(x,y,a,b) for a,b in pairs(rim)]
            verify(P,K)
            rings,=extract(K)[2].values()
            child=Chamber(P,rings,Counter())
            replacement=child.whole(x,y,child.orient((x,y),0,q))
            verify(P,replacement,path=True)
            ends(replacement,key(0,q,x),key(0,q,y))
            replaced[shared]=replacement
    old=verify(P,T,initial=True)
    assert len(replaced)==4
    path=[]
    for j,cell in enumerate(cycle):
        order=replaced.get(cell,[cell])
        if len(set(cycle[j-1])&set(order[0]))!=3:
            order=order[::-1]
        path.extend(order)
    assert nodes(path)==set(P) and len(path)<=2*len(P)-7
    verify(P,path,cycle=True)
    print('branching',len(P),'vertices',len(T),'old',len(path),'cycle',
          sorted(len(f) for f in old.facets if len(f)>3))


if __name__=='__main__':
    printed()
    reductions()
    for mode in ('reflex','aligned'):
        for r in (1,2,5):
            for k in (2,3):
                opposed(k,4,r,mode)
            for k in (2,5):
                for place in (None,0,1):
                    returns(k,3,r,mode,place)
    for k,l in ((2,2),(2,5),(4,5)):
        equal_switch(k,l)
    for k in (2,5,8):
        cofacial(k)
    branching(False)
    branching(True)
    print(dict(stats))
