"""Rational examples with two or four triangles joined at z.

Every private corner has an additional red leaf.  The numerical arrays
are the lifting heights in the affine chart described in the paper.
They are inputs to the exact auditor.  No numerical optimizer is needed.
"""
from itertools import combinations
from pathlib import Path
import sys

assert __debug__ and len(sys.argv)<=2
folder=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/'cactus-meshes'
sys.path.insert(0,str(folder))
from audit import Audit
from cactus import key,nodes,pairs

# Columns of each height row are c,x,l,t,a,r,h,y.
heights={
    (2,"free"):(273,71,269,201,429,169,302,30),
    (2,"tie"):(40,12,47,35,65,37,45,22),
    (2,"blocked"):(818,297,1030,783,1319,758,1058,185),
    (4,"free"):(2394,436,2865,2048,3334,2046,2874,437),
    (4,"tie"):(170,31,175,126,180,113,169,27),
    (4,"blocked"):(301,54,302,218,301,185,293,48)
}


def area(P,a,b,c):
    x,y=P[a]
    X,Y=P[b]
    u,v=P[c]
    return (X-x)*(v-y)-(Y-y)*(u-x)


def rotate(q,k):
    a,b=q
    return (-b,a) if k==4 else (-a,-b)


def data(arms,mode):
    P={0:(0,0)}
    D=[]
    marks=[]
    green=(30,0)
    if arms==2:
        y=(-5,5)
        x=(5,5)
        C={'free':(0,30),'tie':(18,18),'blocked':(26,15)}[mode]
    else:
        y=(2,5)
        x=(5,2)
        C={'free':(21,21),'tie':(25,10),'blocked':(28,9)}[mode]
    for j in range(arms):
        g1=rotate(green,arms)
        u,X,c,t,A,v,h,Y=range(1+8*j,9+8*j)
        b=1+8*((j+1)%arms)
        P[u],P[X],P[Y],P[A]=[tuple(600*i for i in xy)for xy in (green,x,y,C)]
        P[c]=tuple(301*(a+b)for a,b in zip(green,C))
        P[h]=tuple(301*(a+b)for a,b in zip(g1,C))
        P[t]=tuple(200*(a+b+r)for a,b,r in zip(green,C,x))
        P[v]=tuple(200*(a+b+r)for a,b,r in zip(g1,C,y))
        D.extend([(0,X,Y),(0,u,X),(X,u,t),(t,u,c),(t,c,A),(t,A,X),(X,A,Y),
                  (Y,A,v),(v,A,h),(v,h,b),(v,b,Y),(0,Y,b)])
        marks.append((u,X,c,t,A,v,h,Y,b))
        green,x,y,C=map(lambda q:rotate(q,arms),(green,x,y,C))
    assert all(area(P,a,b,c)!=0 for a,b,c in D)
    B=[w for m in marks for w in (m[0],m[2],m[4],m[6])]
    assert all(area(P,v,u,b)>0 for v,u in pairs(B+B[:1]) for b in B if b not in (v,u))
    return P,D,marks


def check(arms,mode):
    P,D,M=data(arms,mode)
    H=heights[arms,mode]
    V={-1:(0,0,0,1)}
    for i in P:
        V[i]=P[i]+(600,10+max(H)+(H[(i-1)%8] if i else 0))
    Q=Audit(V)
    T=[key(-1,*t) for t in D]
    Q.mesh(T)
    assert all(len(f)==3 for f in Q.facets)
    assert min(Q.deg.values())==4
    path=[]
    p,z=-1,0
    red=set(V)-set.union(*(set(f) for f in Q.facets if p in f))
    expected=set()
    for c,x,l,t,a,r,h,y,b in M:
        expected.update(key(*pair) for pair in [(x,t),(y,r),(x,y),(x,z),(y,z)])
        s=area(P,z,x,a)
        assert (s>0)-(s<0)=={'free':1,'tie':0,'blocked':-1}[mode]
        X=[key(p,*tri) for tri in [(z,c,x),(x,c,t),(t,c,l),(t,l,a),(t,a,x)]]
        Y=[key(p,*tri) for tri in [(y,a,r),(r,a,h),(r,h,b),(r,b,y),(z,y,b)]]
        J=[key(p,c,a,l),key(t,c,a,l),key(x,t,c,a)]
        if mode=='free':
            route=X+[key(p,x,z,a),key(x,y,z,a),key(p,y,z,a)]
        elif mode=='tie':
            route=[key(p,z,c,a)]+J+[key(x,z,c,a),key(x,y,z,a),key(p,y,z,a)]
        else:
            route=[key(p,z,c,a)]+J+[key(x,z,c,a),key(p,x,z,a),key(p,x,y,z),key(p,x,y,a)]
        path+=route+Y
    edges={e for f in Q.facets for e in combinations(sorted(set(f)&red),2)}
    assert expected==edges
    assert nodes(path)==set(V)
    assert len(path)<=2*len(V)-6
    Q.mesh(path,cycle=True)
    print(arms,mode,len(V),"sites",len(T),"old",len(path),"new",Q.pairs,"cell pairs")
    return Q.pairs


if __name__=='__main__':
    print('Total cell pairs',sum(check(*name)for name in heights))
