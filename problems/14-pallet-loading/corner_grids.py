"""Maximum packing in at most four homogeneous rectangular grids.

A grid is (left, bottom, tile width, tile height, columns, rows). The
functions solve and certificate accept the original board and tile sides.
A failed certificate search rules out only this representation.
"""
from itertools import combinations
from math import gcd


def _positive(*args):
    if any(type(x) is not int or x<1 for x in args):
        raise ValueError("positive integers required")


def _minimum(lo,hi,a,b,m):
    """Return x minimizing (a*x+b) mod m on the nonempty integer interval."""
    levels=[]
    while True:
        a%=m
        b%=m
        sign=1
        if 2*a>m:
            lo,hi,a,sign=-hi,-lo,m-a,-1
        left=(a*lo+b)//m+1
        right=(a*hi+b)//m
        if left>right:
            x=sign*lo
            break
        levels.append((lo,a,b,m,sign))
        lo,hi,a,m=left,right,-m,a
    while levels:
        lo,a,b,m,sign=levels.pop()
        first=-((b-m*x)//a)
        if (a*lo+b)%m <= (a*first+b)%m:
            first=lo
        x=sign*first
    return x


def _slabs(lo,hi,m):
    """Distance bins at both ends. Interior copies cannot be vertices."""
    yield lo,lo
    if lo<hi:
        yield hi,hi
    end=min(m-1,(hi-lo)//2)
    start=1
    while start<=end:
        stop=min(end,2*start-1)
        yield lo+start,lo+stop
        yield hi-stop,hi-start
        start*=2


def _support(lo,hi,a,b,m,cap):
    """Abscissas including every vertex of the capped residue graph."""
    if lo>hi:
        return
    for l,h in _slabs(lo,hi,m):
        x=_minimum(l,h,a,b,m)
        if (a*x+b)%m<=cap:
            yield x
            if l<h:
                y=_minimum(l,h,-a,cap-b,m)
                if y!=x:
                    yield y


def _boundary(lo,hi,a,b,m,k,le):
    for x in (lo,hi):
        left,right=(lo,min(hi,k-x)) if le else (max(lo,k-x),hi)
        for y in _support(left,right,a,b,m,m-1):
            yield x,y
            yield y,x
    left,right=max(lo,k-hi),min(hi,k-lo)
    for cap in (m-1,(a*k+2*b)%m):
        for x in _support(left,right,a,b,m,cap):
            yield x,k-x


def _pairs(lo,hi,a,b,m,k,le=True):
    """A universal list for weighted sums of two identical floor graphs.

    Each variable runs over [lo,hi]. Their sum is at most k, or at
    least k if le is false. The wall lengths need never be scanned.
    """
    levels=[]
    while lo<=hi and (2*lo<=k if le else 2*hi>=k):
        a%=m
        b%=m
        sign=1
        if 2*a>m:
            lo,hi,a,k,le,sign=-hi,-lo,m-a,-k,not le,-1
        levels.append((lo,hi,a,b,m,k,le,sign))
        if not a:
            break
        lo,hi=(a*lo+b)//m+1,(a*hi+b)//m
        k=(a*(k-1)+2*b)//m+int(not le)
        a,m=-m,a
    candidates=[]
    while levels:
        lo,hi,a,b,m,k,le,sign=levels.pop()
        lift=[(-((b-m*i)//a),-((b-m*j)//a)) for i,j in candidates]
        lift.extend(_boundary(lo,hi,a,b,m,k,le))
        candidates=[(sign*x,sign*y) for x,y in lift]
    return sorted(set(candidates))


def _short_pairs(n,d,m):
    """A constant list when the two tile sides differ by one.

    Here d is the least nonnegative index at which the floor numerator
    vanishes modulo m. Interior jump indices form a single progression.
    """
    yield 0,0
    yield 0,n
    yield n,0
    if n<d:
        return
    last=d+(n-d)//m*m
    for x in (d,last):
        yield x,0
        yield 0,x
        yield x,n-x
        yield n-x,x
    if n>=2*d:
        stop=d+(n-2*d)//m*m
        yield d,d
        yield stop,d
        yield d,stop


def _counts(W,u,v):
    n=W//v
    if abs(u-v)==1:
        pairs=sorted(set(_short_pairs(n,((v-u)*W)%u,u)))
    else:
        pairs=_pairs(0,n,-v,W,u,n)
    return [((W-v*x)//u,x,y,(W-v*y)//u) for x,y in pairs]


def _search(A,B,a,b,goal=None):
    _positive(A,B,a,b)
    g=gcd(a,b)
    W,H=A//g,B//g
    U,V=a//g,b//g
    area=W*H//(U*V)
    if not area or (goal is not None and area<goal):
        return 0,()
    if goal is None:
        goal=area
    best=0
    records=()
    for u,v in ((U,V),(V,U)):
        columns=_counts(W,u,v)
        rows=_counts(H,u,v)
        for l,x,y,r in columns:
            for p,s,t,q in rows:
                n=l*s+x*q+y*p+r*t
                if n<=best:
                    continue
                data=((0,0,u,v,l,s),(W-v*x,0,v,u,x,q),
                      (0,H-u*p,v,u,y,p),(W-u*r,H-v*t,u,v,r,t))
                records=tuple((g*X,g*Y,g*w,g*h,c,d)
                              for X,Y,w,h,c,d in data if c and d)
                best=n
                if best>=goal:
                    return best,records
    return best,records


def solve(A,B,a,b):
    """Maximum capacity and a corresponding list of at most four grids."""
    return _search(A,B,a,b)


def certificate(A,B,a,b,n):
    """A certificate for n, or None if four grids have insufficient capacity."""
    _positive(n)
    count,records=_search(A,B,a,b,n)
    return records if count>=n else None


def verify(A,B,a,b,n,records):
    """Check an affirmative certificate on the actual board in at most six comparisons of grid pairs."""
    _positive(A,B,a,b,n)
    if type(records) not in (tuple,list) or not 1<=len(records)<=4:
        return False
    width=max(A,B).bit_length()
    bounds=[]
    total=0
    for t in records:
        if type(t) is not tuple or len(t)!=6 or any(type(z) is not int for z in t):
            return False
        x,y,w,h,c,r=t
        if any(z.bit_length()>width for z in (x,y,c,r)):
            return False
        if min(x,y)<0 or min(c,r)<1 or (w,h) not in ((a,b),(b,a)):
            return False
        right,top=x+w*c,y+h*r
        if right>A or top>B:
            return False
        bounds.append((x,y,right,top))
        total+=c*r
    for (x,y,X,Y),(l,s,L,S) in combinations(bounds,2):
        if max(x,l)<min(X,L) and max(y,s)<min(Y,S):
            return False
    return total>=n


def encode(A,B,a,b,n):
    """Three size bits followed by records in the order x,y,orientation,c,r."""
    plan=certificate(A,B,a,b,n)
    if plan is None:
        return None
    width=max(A,B).bit_length()
    def field(x):
        return format(x,f"0{width}b")
    chunks=[format(len(plan),"03b")]
    for x,y,u,v,c,r in plan:
        turn="0" if (u,v)==(a,b) else "1"
        chunks.append(field(x)+field(y)+turn+field(c)+field(r))
    return "".join(chunks)


def verify_bits(A,B,a,b,n,word):
    """Verify a raw binary certificate without calling the optimizer."""
    _positive(A,B,a,b,n)
    width=max(A,B).bit_length()
    stride=4*width+1
    if type(word) is not str or not 3+stride<=len(word)<=3+4*stride:
        return False
    if any(bit not in "01" for bit in word):
        return False
    size=int(word[:3],2)
    if not 1<=size<=4 or len(word)!=3+stride*size:
        return False
    def field(j):
        return int(word[j:j+width],2)
    decoded=[]
    for i in range(size):
        j=3+i*stride
        k=j+2*width
        u,v=(a,b) if word[k]=="0" else (b,a)
        decoded.append((field(j),field(j+width),u,v,field(k+1),field(k+1+width)))
    return verify(A,B,a,b,n,decoded)

