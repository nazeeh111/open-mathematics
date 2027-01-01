"""All shuffles are possible below twice the tile area on a full rectangle."""
from math import gcd
from labeled import need
from interfaces import Line,raw


def onset(r,h,w):
    return h*(r*pow(h,-1,w)%w)


def feasible_side(a,b,t,A,B):
    """Test a raw pair from a straight left wall, H<2ab, permitting right overhang."""
    if t<0 or a*len(A)+b*len(B)>=2*a*b:return False
    for h,w,seq,other in [(a,b,A,B),(b,a,B,A)]:
        nz=[j for j,r in enumerate(seq) if r]
        if not nz:continue
        if any(other) or len(nz)!=w or nz[-1]-nz[0]!=w-1:return False
        r=seq[nz[0]]
        if any(seq[j]!=r for j in nz):return False
        if onset(r,h,w)>t:return False
    return True


def two_sides(W,a,b,t,A,B):
    return (feasible_side(a,b,t,A,B) and
            feasible_side(a,b,W-1-t,tuple((W-x)%b for x in A),tuple((W-x)%a for x in B)))


def side(a,b,t,A,B,order):
    """Reconstruct an arbitrary desired interleaving from x=0 through column t."""
    if not feasible_side(a,b,t,A,B):return
    need(order.count('A')==len(A) and order.count('B')==len(B) and len(order)==len(A)+len(B))
    y=0
    i=j=0
    bands=[]
    for letter in order:
        if letter=='A':
            r=A[i];i+=1;h=a;w=b
        else:
            r=B[j];j+=1;h=b;w=a
        bands.append((w,y,h,r))
        y+=h
    nz=[i for i,band in enumerate(bands) if band[3]]
    out=[]
    if nz:
        l,r=nz[0],nz[-1]
        w,y,h,phase=bands[l]
        x=onset(phase,h,w)
        top=bands[r][1]+h
        for k in range(y,top,w):
            out.extend((j,k,h,w) for j in range(0,x,h))
    else:l,r,x=1,0,0
    for i,(w,y,h,_) in enumerate(bands):
        out.extend((j,y,w,h) for j in range(x if l<=i<=r else 0,t+1,w))
    return out


def construct(W,H,a,b,t,A,B,order=None):
    need(all(type(x)==int for x in (W,H,a,b,t)) and 2<=a<b and gcd(a,b)==1)
    need(0<=t<W and 0<H<2*a*b)
    need(all(type(x)==int and 0<=x<w for seq,w in ((A,b),(B,a)) for x in seq))
    if a*len(A)+b*len(B)!=H or not two_sides(W,a,b,t,A,B):return
    if order is None:order='A'*len(A)+'B'*len(B)
    left=side(a,b,t,A,B,order)
    right=side(a,b,W-1-t,tuple((W-x)%b for x in A),tuple((W-x)%a for x in B),order)
    out=left+[(W-x-w,y,w,h) for x,y,w,h in right if W-x-w>t]
    need(raw(out,a,b,0,t,0,H)==(Line(0,t,0,H,A,B),order))
    return out
