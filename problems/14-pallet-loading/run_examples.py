"""Families with prescribed omissions for checking the forced crossing reader.

The corridor oracle starts with the complete list. The tested decoder gets
only the retained marks. Coordinates in this module are anchor coordinates.
"""
from itertools import accumulate, pairwise

from diagonal_packets import Board, Packet


def overlaps(A,B):
    return max(A[0],B[0])<min(A[1],B[1])


def meets(A,B):
    return overlaps(A[0],B[0]) and overlaps(A[1],B[1])


def order(a,b,c):
    return int(a<b<c)-int(a>b>c)


def pattern(r,s):
    p=[]
    for i in range(r):
        p.extend((2*r-1)*j+r-1-i for j in range(s))
        if i<r-1:
            p.extend((2*r-1)*j+r+i for j in reversed(range(s-1)))
    assert sorted(p)==list(range(r*s+(r-1)*(s-1)))
    return p


def layout(p,sign=1,nonunit=True,extra_x=(),extra_y=(),weights=None):
    """Inflate a permutation and add full period strips at selected levels."""
    n=len(p)
    m=[1]*n if weights is None else weights
    N=sum(m)
    l,h=(3,4) if nonunit else (1,1)
    t=N+6
    a=h*t+(sign if nonunit else 0)
    b=l*t+sign
    assert b*h-a*l==sign
    X,Y=N*l+len(extra_y)*b,N*h+len(extra_x)*a
    P=Board(a*X+sign,b*Y-sign,a,b)
    assert P.t==N-1 and P.p==len(extra_y) and P.q==len(extra_x)
    inv=sorted(range(n),key=p.__getitem__)
    x=list(accumulate([l*m[i] for i in inv],initial=0))
    y=list(accumulate([h*v for v in m],initial=0))
    boxes=[Packet(x[j],y[i],sign,sign,m[i]) for i,j in enumerate(p)]
    for k,yy in enumerate(extra_y):
        xx=N*l+k*b
        boxes.extend([Packet(xx,yy,-sign,sign),Packet(xx+b-l,yy,sign,sign)])
    for k,xx in enumerate(extra_x):
        yy=N*h+k*a
        boxes.extend([Packet(xx,yy,sign,-sign),Packet(xx,yy+a-h,sign,sign)])
    return P,boxes


def dense(r,s,sign=1,nonunit=True):
    p=pattern(r,s)
    N=len(p)
    l,h=(3,4) if nonunit else (1,1)
    ex=[j*l for j in list(range(r))+list(range(N-r,N))]
    ey=[j*h for j in list(range(s))+list(range(N-s,N))]
    return layout(p,sign,nonunit,ex,ey)


def corridors(geometry,barriers,bounds,axis):
    """axis 1 for row lists and 0 for column lists."""
    across=1-axis
    cuts=sorted(set(bounds[axis]).union(*(geometry[i][axis] for i in barriers)))
    results=[]
    active={}
    for c,d in pairwise(cuts):
        hits=sorted((geometry[i][across],i) for i in barriers if overlaps(geometry[i][axis],(c,d)))
        intervals=[((0,0),-1)]+hits+[((bounds[across][1],bounds[across][1]),-2)]
        new={}
        for ((u,v),left),((w,z),right) in pairwise(intervals):
            if v>=w:
                assert v==w
                continue
            key=(left,right)
            if key in active:
                num=active[key]
                assert results[num][axis][1]==c and results[num][across]==(v,w)
                results[num][axis]=(results[num][axis][0],d)
            else:
                num=len(results)
                results.append([None,None])
                results[num][axis]=(c,d)
                results[num][across]=(v,w)
            new[key]=num
        active=new
    return [tuple(v) for v in results]


def coords(P,boxes):
    out=[]
    for z in boxes:
        x,y,r,t=P.span(z)
        out.append(((x,r),(y,t)))
    return out


def lists(P,boxes):
    geometry=coords(P,boxes)
    barriers={i for i,z in enumerate(boxes) if z.sx!=P.small or z.sy!=P.small}
    bounds=((0,P.X),(0,P.Y))
    for axis in [0,1]:
        for rect in corridors(geometry,barriers,bounds,axis):
            hits=sorted([k for k,geo in enumerate(geometry) if k not in barriers and meets(rect,geo)],
                        key=lambda k:geometry[k][axis])
            if hits:
                yield axis,rect,hits


def select(P,boxes):
    """Witness provider. Select protected, heavy and unblocked targets only."""
    geometry=coords(P,boxes)
    retained={i for i,z in enumerate(boxes) if z.sx!=P.small or z.sy!=P.small or z.m!=1}
    directions={}
    for axis,rect,hits in lists(P,boxes):
        retained.update((hits[0],hits[-1]))
        for a,b,c in zip(hits,hits[1:],hits[2:]):
            directions[b,axis]=order(*(geometry[j][1-axis][0] for j in (a,b,c)))
    for i in range(len(boxes)):
        if i not in retained and directions[i,0]*directions[i,1]!=-1:
            retained.add(i)
    return [boxes[i] for i in sorted(retained)]
