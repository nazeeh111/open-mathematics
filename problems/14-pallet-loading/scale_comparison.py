"""Small exact comparison of PLP support bounds. Python 3.10+, standard library only.

This cross-check intentionally enumerates all integer grid crossings in piecewise
linear support coordinates. It is not the binary-polynomial algorithm.
All input tuples use (board width W, board height D, long side b, short side a).
"""
from fractions import Fraction as Q
from functools import cache
from itertools import pairwise, product
from math import ceil, floor

def frac(t):
    return t - floor(t)

def barnes(x,y):
    r,s=frac(x),frac(y)
    return x*y-min(r*s,(1-r)*(1-s))

@cache
def rows(L,a,b):
    return [(j,(L-b*j)//a) for j in range(L//b+1)]

@cache
def support(L,a,b,t):
    return max(i+j*t for j,i in rows(L,a,b))

@cache
def knots(L,a,b):
    lines=rows(L,a,b)
    out={Q(0)}
    for j,i in lines:
        for h,g in lines[j+1:]:
            if g==i:
                continue
            t=Q(i-g,h-j)
            if i+j*t==support(L,a,b,t):
                out.add(t)
    return tuple(sorted(out))

def vertices(L,a,b):
    """All support knots and all integer support values between them."""
    ts=knots(L,a,b)
    pts={t:support(L,a,b,t) for t in ts}
    for t,u in pairwise(ts):
        v,w=pts[t],pts[u]
        for j in range(floor(v)+1,ceil(w)):
            pts[t+(u-t)*(j-v)/(w-v)]=Q(j)
    return sorted(pts.items())

def cuts(W,D,b,a):
    """All vertices of the subdivision by support knots and X,Y,X+Y integers."""
    p,q=vertices(W,a,b),vertices(D,a,b)
    for (z,x),(w,y) in product(p,q):
        yield (z,w,barnes(x,y))
    for swap in [False,True]:
        r,s=(q,p) if swap else (p,q)
        for z,x in r:
            for (w,y),(u,v) in pairwise(s):
                for j in range(floor(x+y)+1,ceil(x+v)):
                    h=w+(u-w)*(j-x-y)/(v-y)
                    yield (h,z,barnes(x,j-x)) if swap else (z,h,barnes(x,j-x))

def caps(W,D,b,a):
    return [(Q(1),Q(0),Q((W//b)*(D//a))),(Q(0),Q(1),Q((W//a)*(D//b)))]

def scale(W,D,b,a):
    return set(caps(W,D,b,a)+list(cuts(W,D,b,a))+[(w,z,c) for z,w,c in cuts(W,D,a,b)])

def area(W,D,b,a):
    """The product area test includes all four kinds of zero-length limits."""
    # Take limits in either ratio separately, keeping the other positive.
    # One infinite ratio gives at best the corresponding orientation cap.
    return set(caps(W,D,b,a)+[(z,w,support(W,a,b,z)*support(D,a,b,w))
        for z,w in product(knots(W,a,b),knots(D,a,b))])

def isermann(W,D,b,a):
    """The original profiles with perfect-partition budgets."""
    t=Q(b,a)
    X,Y=support(W,a,b,t),support(D,a,b,t)
    return ([(z,t,support(W,a,b,z)*Y) for z in knots(W,a,b)]
           +[(t,w,X*support(D,a,b,w)) for w in knots(D,a,b)]
           +[(Q(1),Q(0),(W//b)*Y),(Q(0),Q(1),X*(D//b))])

def interval(cuts,n,trace=False):
    low,high=Q(0),Q(n)
    l=h=None
    for z,w,c in sorted(cuts):
        if z>w and (v:=(c-w*n)/(z-w))<high:
            high,h=v,(z,w,c)
        if z<w and (v:=(c-w*n)/(z-w))>low:
            low,l=v,(z,w,c)
        if z==w and z*n>c:
            if trace:
                print('equal',(z,w,c))
            return Q(1),Q(0)
    if trace:
        print('interval',str(low),str(high),l,h)
    return low,high

def bound(cuts,start,integral=True):
    for n in range(start,-1,-1):
        low,high=interval(cuts,n)
        if (ceil(low)<=floor(high) if integral else low<=high):
            return n
    raise RuntimeError

def same(W,D,b,a,N):
    """Enumerate every breakpoint of the common-ratio Barnes family relevant to N."""
    # The original ratio gives an upper bound below N+1.
    # For t small use F>=floor(W/a0)*floor(D/a0). For t large use
    # F>=floor(W/b0)*floor(D/b0)*t^2-1/4.
    best=None
    for a0,b0 in [(a,b),(b,a)]:
        lo=Q((W//a0)*(D//a0),N+1)
        hi=max(Q(1),Q(N+2,(W//b0)*(D//b0)))
        ts=sorted({lo,hi}|{t for L in [W,D] for t in knots(L,a0,b0) if lo<t<hi})
        for t,u in pairwise(ts):
            x,y=support(W,a0,b0,t),support(D,a0,b0,t)
            v,h=support(W,a0,b0,u),support(D,a0,b0,u)
            # F/t is linear in 1/t between knots and crossings.
            vals={t,u}
            for A,B in [(x,v),(y,h),(x+y,v+h)]:
                # Skip regions already beyond the trivial upper bound.
                if x*y-Q(1,4)>(N+1)*u:
                    continue
                for j in range(floor(A)+1,ceil(B)):
                    vals.add(t+(u-t)*(j-A)/(B-A))
            for s in vals:
                X=x+(v-x)*(s-t)/(u-t)
                Y=y+(h-y)*(s-t)/(u-t)
                test=(barnes(X,Y)/s,a0,b0,s,X,Y)
                if best is None or test<best:
                    best=test
    return best

def report(case,trace=False):
    W,D,b,a=case
    N=W*D//(a*b)
    B=min(floor(barnes(Q(W,t),Q(D,t))*Q(t*t,a*b)) for t in [a,b])
    I,A,S=isermann(*case),area(*case),scale(*case)
    C=same(*case,N)
    scores=(N,B,bound(I,N,False),bound(I,N),bound(A,N,False),bound(A,N),
            floor(C[0]),bound(S,N,False),bound(S,N))
    print(case,*scores)
    if trace:
        print(C)
        interval(S,N,True)
    return scores

def real_opt(test):
    """Solve the continuous two-orientation LP by the envelope in H proportion."""
    # For a fraction q=k/(k+l), each cut gives a lower bound on reciprocal size.
    slopes={}
    for z,w,c in sorted(set(test)):
        assert c>0
        m,h=(z-w)/c,w/c
        if m not in slopes or h>slopes[m][0]:
            slopes[m]=(h,(z,w,c))
    lines=[]
    for m,(h,cut) in sorted(slopes.items()):
        x=None
        while lines:
            left,M,H,_=lines[-1]
            x=(H-h)/(m-M)
            if left is None or x>left:
                break
            lines.pop()
        lines.append((None if not lines else x,m,h,cut))
    pts={Q(0),Q(1)}|{x for x,_,_,_ in lines if x is not None and 0<x<1}
    value,q=min((max(m*t+h for _,m,h,_ in lines),t) for t in pts)
    active=[cut for _,m,h,cut in lines if m*q+h==value]
    n=1/value
    assert all(n*(q*z+(1-q)*w)<=c for z,w,c in test)
    return n,q*n,active


if __name__=='__main__':
    for case in [(6,6,4,1),(9,8,5,2),(19,19,7,2),(14,13,4,3),(24,22,5,3),(32,22,5,4),(43,26,7,3)]:
        report(case,True)
