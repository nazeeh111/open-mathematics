"""Independent checks of the printed small route and rejection of corrupt input."""
from collections import Counter

from audit import Audit
from cactus import Chamber, extract, key
from examples import flat_corner, point


def reject(f):
    try:
        f()
    except AssertionError:
        return
    raise RuntimeError("Damaged input was accepted")


def printed():
    P,T=flat_corner()
    A,B,X,Y,W,Z=range(6)
    assert all(2*P[Y][j]+3*P[Z][j]==3*P[B][j]+P[X][j]+P[W][j] for j in range(4))
    expected=[key(A,X,Y,W),key(Y,Z,X,W),key(Y,Z,B,W),key(Y,Z,B,X)]
    _,_,C=extract(T)
    R,=C.values()
    chamber=Chamber(P,R,Counter())
    result=chamber.whole(A,B,(X,Y,W,Z))
    assert result==expected
    checker=Audit(P)
    checker.mesh(result,path=True)
    reject(lambda:checker.mesh(result[:-1],path=True))
    reject(lambda:checker.mesh(result+result[:1],path=True))
    reject(lambda:checker.mesh([result[i] for i in (0,2,1,3)],path=True))
    print("Printed passage, affine identities and three rejection tests passed.")


def repeated_clips():
    # A heptagonal facet contains the successive quadrilaterals.
    k=26
    spine=[point((k-j*j,j,k-j*j)) for j in range(-5,6,2)]
    P=dict(enumerate([point((0,0,0)),point((0,0,8*k*k))]+spine+
                     [point((-2*k,5,1)),point((-2*k,-5,1))]))
    rim=list(range(2,len(P)))
    T=[key(0,1,i,j) for i,j in zip(rim,rim[1:]+rim[:1])]
    checker=Audit(P)
    checker.mesh(T)
    assert sorted(len(f) for f in checker.facets if len(f)>3)==[7]
    root,=extract(T)[2].values()
    counts=Counter()
    chamber=Chamber(P,root,counts)
    x,y=rim[0],rim[-1]
    result=chamber.whole(0,1,chamber.orient((0,1),x,y))
    shell=checker.mesh(result,path=True)
    for tip,cell in ((0,result[0]),(1,result[-1])):
        face=key(tip,x,y)
        assert face in shell and set(face)<set(cell)
    assert counts['flat corner']==4 and len(result)==2*len(P)-8
    print("Four successive clips inside one heptagonal facet passed.")


def negative():
    P={i:point(s) for i,s in enumerate([(0,0,-3),(0,0,3),(2,0,0),
                                         (1,2,0),(-1,2,0),(-2,0,0),(0,-2,0)])}
    T=[key(p,2,i,i+1) for p in (0,1) for i in range(3,6)]
    q=Audit(P)
    q.mesh(T)
    reject(lambda:extract(T))
    print("Valid pull rejected as noncactus. Edges 24 and 25 occur in one triangle.")


if __name__=="__main__":
    printed()
    repeated_clips()
    negative()
