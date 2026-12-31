"""Arithmetic for a two-parameter family of box runs on an index rectangle."""
from itertools import product

def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def const(c):return (c,0,0)
def mul(a,k):return tuple(z*k for z in a)
def at(a,g,i):return a[0]+g*a[1]+i*a[2]


def range_intervals(n,a,b,c):
    """Integers 0<=i<n satisfying a+b*i<c."""
    if b<0:return max(0,min(n,1+(a-c)//(-b))),n
    if b>0:return 0,max(0,min(n,1+(c-a-1)//b))
    return (0,n) if a<c else (0,0)


def moments(l,r):
    if l>=r:return 0,0,0
    return r-l,(r-l)*(r+l-1)//2,((r-1)*r*(2*r-1)-(l-1)*l*(2*l-1))//6


def total(rect,A,B=(1,0,0)):
    """Sum the product of two affine forms over an integer rectangle."""
    g0,g1,i0,i1=rect
    g,gx,gxx=moments(g0,g1)
    i,ix,ixx=moments(i0,i1)
    c,a,b=A
    C,A,B=B
    return (c*C*g*i+(a*C+c*A)*gx*i+(b*C+c*B)*ix*g+
            a*A*gxx*i+b*B*ixx*g+(a*B+b*A)*gx*ix)


def intersect(A,B):
    return max(A[0],B[0]),min(A[1],B[1]),max(A[2],B[2]),min(A[3],B[3])


def select(rows,cols,affine,cut):
    """Region f(g,i)<cut. One stride exceeds the other axis's total variation."""
    if not rows or not cols:return []
    c,a,b=affine
    revx=a<0;revy=b<0
    if revx:
        c+=(rows-1)*a
        a=-a
    if revy:
        c+=(cols-1)*b
        b=-b
    swap=(b>a*(rows-1))
    if swap:
        a,b=b,a
        rows,cols=cols,rows
    assert rows==1 or a>b*(cols-1) or a==b==0,(affine,rows,cols)
    _,full=range_intervals(rows,c+b*(cols-1),a,cut)
    _,part=range_intervals(rows,c,a,cut)
    assert full<=part<=full+1
    rects=[]
    if full:rects.append((0,full,0,cols))
    if part>full:
        _,k=range_intervals(cols,c+a*full,b,cut)
        assert 0<k<cols
        rects.append((full,full+1,0,k))
    if swap:
        rects=[(m,n,l,r) for l,r,m,n in rects]
        rows,cols=cols,rows
    if revx:rects=[(rows-r,rows-l,m,n) for l,r,m,n in rects]
    if revy:rects=[(l,r,cols-n,cols-m) for l,r,m,n in rects]
    return rects


def first(n,f):
    i,j=0,n
    while i<j:
        mid=(i+j)//2
        if f(mid):j=mid
        else:i=mid+1
    return i


class Sheet:
    """Runs comprise pairs (+,-), optionally followed by a final +."""
    def __init__(self,G,I,x,y,u,z,pairs,extra,values,boxat,axis):
        self.G,self.I=G,I
        self.rect=(0,G,0,I)
        self.coords=(x,y,u,z)
        self.axis=axis
        self.pairs=pairs
        self.extra=extra
        self.values=values
        self.boxat=boxat
        self.panels=plus(mul(pairs,2),const(extra))
        self.counts=plus(mul(pairs,sum(values)),const(values[0]*extra))
        self.capacity=total(self.rect,self.counts)
        for g,i in product({0,G-1},{0,I-1}):
            l,d,r,t=(at(v,g,i) for v in self.coords)
            assert l<r and d<t
            assert at(pairs,g,i)>=0

    def tile(self,k):
        assert 0<=k<self.capacity
        def rows(n):return total((0,n,0,self.I),self.counts)
        g=first(self.G,lambda g:rows(g+1)>k)
        k-=rows(g)
        def cols(n):return total((g,g+1,0,n),self.counts)
        i=first(self.I,lambda i:cols(i+1)>k)
        k-=cols(i)
        z,k=divmod(k,sum(self.values))
        b=int(k>=self.values[0])
        return self.boxat(g,i,2*z+b).tile(k-self.values[0]*b)

    def below(self,s):
        x,y,u,z=self.coords
        width=sub(u,x)
        return sum(sgn*total(rect,width,sub(const(s),v))
                   for v,sgn in ((y,1),(z,-1))
                   for rect in select(self.G,self.I,v,s))

    def before(self,r,s,flip=False,phase=False):
        x,y,u,z=self.coords
        if flip:x,y,u,z=y,x,z,u
        if phase:
            count=self.panels if self.axis==int(flip) else const(1)
            target=select(self.G,self.I,u,r+1)
            return sum(sgn*total(intersect(R,Q),count)
                   for v,sgn in ((y,1),(z,-1))
                   for R in select(self.G,self.I,v,s+1) for Q in target)
        return sum(a*b*total(intersect(R,Q),sub(const(r),v))
                   for t,a in ((y,1),(z,-1))
                   for R in select(self.G,self.I,t,s+1)
                   for v,b in ((x,1),(u,-1))
                   for Q in select(self.G,self.I,v,r))
