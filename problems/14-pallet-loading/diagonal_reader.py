"""Random access to a packing in the complementary-corner family.

The public entry point is Reader(a,t,p,q).  Indices are zero based.
Tile answers are (left,bottom,width,height).  All arithmetic is exact.
No loop is proportional to any of a, t, p, q or the tile count.
"""
from dataclasses import dataclass
from diagonal_template import Template


def limit(p,q,e):
    return 2*p*q+(p%2*(q%2) if e else 2-p-q-(p+q)%2)


def first(n,predicate):
    """First i in [0,n) with true predicate, default n."""
    lo,hi=0,n
    while lo<hi:
        mid=(lo+hi)//2
        if predicate(mid):
            hi=mid
        else:
            lo=mid+1
    return lo


def reduce_core(p,q,e,r):
    """Return core width and height counts, largest first, before transposing."""
    if not r:
        return 0,0
    if q<1 or r>limit(p,q,e):
        raise ValueError('The area bound is unattainable.')
    if r<=limit(q,q,e):
        s=first(q,lambda x:limit(x+1,x+1,e)>=r)+1
        return s,s-int(s>1 and limit(s,s-1,e)>=r)
    return q+1+first(p-q,lambda x:limit(x+q+1,q,e)>=r),q


@dataclass(frozen=True)
class Class:
    start:int
    count:int

    def index(self,k):
        return self.start+4*k

    def before(self,i):
        return min(self.count,max(0,(i+3-self.start)//4))

    def contains(self,i):
        return 0<=i-self.start<4*self.count and (i-self.start)%4==0

    def last(self):
        return self.index(self.count-1)


def classes(n,marks):
    """Split at specified exceptional cell positions and by residues mod 4."""
    ends=sorted({0,n}|{v for i in marks for v in (i,i+1) if 0<=v<=n})
    return [Class(h,(u-h+3)//4) for l,u in zip(ends,ends[1:]) for h in range(l,min(l+4,u))]


@dataclass(frozen=True)
class Entry:
    i:Class
    j:Class
    h:int
    v:int
    sign:int
    horizontal:int
    anchors:int


@dataclass(frozen=True)
class Macro:
    x:int
    y:int
    u:int
    z:int
    h:int
    v:int

    def physical(self,a,b):
        return (a*self.x+self.h,b*self.y-self.v,a*self.u+1-self.h,b*self.z-1+self.v,b,a)


def cut(n,d,c):
    """Integer interval k in [0,n) satisfying c+d*k >= 0."""
    if d>0:
        return max(0,min(n,-(c//d))),n
    if d<0:
        return 0,max(0,min(n,1+c//(-d)))
    return 0,n if c>=0 else 0


def clipped(l,u,b,d,w):
    """Sum clamp(b+d*k,0,w) over l <= k < u."""
    if u<=l:
        return 0
    def positive(c):
        i,j=cut(u,d,c)
        i=max(i,l)
        return max(0,j-i)*(2*c+d*(i+j-1))//2
    return positive(b)-positive(b-w)


class Reader:
    def __init__(self,a,t,p,q):
        if a%2==0 or not 1<=t<=a-2 or min(p,q)<0:
            raise ValueError('Outside the complementary-corner family.')
        b=a+2
        r,e=divmod(t,2)
        self.a,self.b,self.t,self.p,self.q=a,b,t,p,q
        self.flip=p<q
        c,d=reduce_core(max(p,q),min(p,q),e,r)
        self.signed_label=Template(c,d,e,r,self.flip).signed_label
        diff=limit(c,d,e)-r if r else 0
        f=diff-int(not e and c%2 and d%2)
        self.shift=int(f<0)
        self.z,self.s=divmod(max(f,0),4)
        self.z*=4
        if self.flip:
            c,d=d,c
        X,Y=2*c+1+e,2*d+1+e
        self.X,self.Y=X,Y
        self.U,self.V=(b*X+t+1)//2,(a*Y+t+1)//2
        self.W0,self.H0=a*self.U+1,b*self.V-1
        self.W,self.H=self.W0+(p-c)*a*b,self.H0+(q-d)*a*b
        self.n=(self.W*self.H-t)//(a*b)
        xmarks={0,1,2,3,4,5,6,7}
        ymarks={0,1,2,3,4,5,6,7}|set(range(self.z-5,self.z+10))
        if self.flip:
            xmarks,ymarks=ymarks,xmarks
        self.I=classes(X,xmarks|set(range(X-8,X)))
        self.J=classes(Y,ymarks|set(range(Y-8,Y)))
        self.entries=[]
        self.rows={}
        self.columns={}
        self._blocks={}
        for j in self.J:
            for i in self.I:
                h,v,m=self.bits(i.start,j.start)
                if not m:
                    continue
                s=(-1)**(h+v)
                ph=(a+1-2*h)*(b+1-2*v)//4
                an=(b+1-2*h)*(a+1-2*v)//4
                en=Entry(i,j,h,v,s,ph,an)
                self.entries.append(en)
                self.rows.setdefault(j,[]).append(en)
                self.columns.setdefault(i,[]).append(en)
        assert sum(o.sign*o.i.count*o.j.count for o in self.entries)==t+1
        self.nh=self.prefix(Y,'horizontal')
        self.nv=self.U*self.V-self.prefix(Y,'anchors')
        assert (self.nh+self.nv)*a*b+t==self.W0*self.H0
        self.extra=[]
        def add(l,k,u,z,w,h):
            if l<u and k<z:
                assert (u-l)%w==(z-k)%h==0
                self.extra.append((l,k,u,z,w,h))
        stop=a*((b+1)//2)
        add(self.W0,0,self.W,stop,b,a)
        add(self.W0,stop,self.W,self.H0,a,b)
        stop=b*((a+1)//2)
        add(0,self.H0,stop,self.H,b,a)
        add(stop,self.H0,self.W,self.H,a,b)
        assert self.n==self.nh+self.nv+sum((u-x)*(z-y)//(a*b) for x,y,u,z,_,_ in self.extra)

    def weight(self,i,j):
        if not i or not j:
            return 0
        if i==self.X:
            return j%2
        if j==self.Y:
            return i%2
        if self.t==1:
            return 1
        if self.flip:
            i,j=j,i
        z,s=self.z,self.s
        if i<=2 and j<=z:
            return 0
        w=(1+(i+j+self.shift)//2)%2
        if (s%2 or (s==2 and z==0)) and (i,j)==(1,z+3):
            w^=1
        if s>=2 and (i,j)==(3,z+1+int(z==0 and s==3)):
            w^=1
        return w

    def bits(self,i,j):
        w=self.weight
        h=w(i,j)^w(i,j+1)
        v=w(i,j)^w(i+1,j)
        return h,v,h^w(i+1,j)^w(i+1,j+1)

    def prefix(self,j,field):
        return sum(getattr(o,field)*o.i.count*o.j.before(j) for o in self.entries)

    def line(self,j,transpose=False):
        classes,lines=(self.I,self.columns) if transpose else (self.J,self.rows)
        c=next(c for c in classes if c.contains(j))
        return [(o.j if transpose else o.i,o) for o in lines[c]]

    def macro(self,i,j):
        h,v,m=self.bits(i,j)
        if not m:
            return None
        k=self.signed_label(j,i,True)
        l=self.signed_label(i,j)
        assert 0<=k<=self.t and 0<=l<=self.t and (i+k+h)%2==(j+l+v)%2==0
        x=(self.b*i+k+h)//2
        y=(self.a*j+l+v)//2
        return Macro(x,y,x+(self.b+1)//2-h,y+(self.a+1)//2-v,h,v)

    def raw_lines(self,j,transpose=False):
        # Blocks along one coarse row. Values x,y are initial anchor coordinates,
        # dx,dy the increments after advancing the progression by four cells.
        for c,o in self.line(j,transpose):
            def xy(i):
                m=self.macro(j,i) if transpose else self.macro(i,j)
                return (m.y,m.x,m.z-m.y,m.u-m.x) if transpose else (m.x,m.y,m.u-m.x,m.z-m.y)
            x,y,w,h=xy(c.start)
            dx,dy=0,0
            if c.count>1:
                xx,yy,_,_=xy(c.start+4)
                dx,dy=xx-x,yy-y
            yield c.count,x,y,dx,dy,w,h

    def lines(self,j,transpose=False):
        # Interpolate the other progression too, keeping only a constant
        # number of representatives even after many unrelated tile queries.
        classes=self.I if transpose else self.J
        c=next(c for c in classes if c.contains(j))
        def at(j0):
            if (j0,transpose) not in self._blocks:
                self._blocks[j0,transpose]=tuple(self.raw_lines(j0,transpose))
            return self._blocks[j0,transpose]
        rows=at(c.start)
        if c.start==j:
            return rows
        next_rows=at(c.start+4)
        k=(j-c.start)//4
        return tuple(tuple(x+k*(y-x) for x,y in zip(row,second))
                     for row,second in zip(rows,next_rows))

    def near(self,s,transpose=False):
        step,n=(self.b,self.X) if transpose else (self.a,self.Y)
        j=(2*s)//step
        return range(max(0,j-1),min(n,j+1))

    def below(self,s):
        if s==self.V:
            return self.nv
        rows=self.near(s)
        occ=self.prefix(rows.start,'anchors')
        for j in rows:
            for n,x,y,dx,dy,w,h in self.lines(j):
                occ+=w*clipped(0,n,s-y,-dy,h)
        return self.U*s-occ

    def before(self,r,s,transpose=False,phase=False):
        occ=0
        for j in self.near(s,transpose):
            for n,x,y,dx,dy,w,h in self.lines(j,transpose):
                l1,u1=cut(n,-dy,s-y)
                l2,u2=cut(n,dy,y+h-1-s)
                l,u=max(l1,l2),min(u1,u2)
                if phase:
                    l3,u3=cut(n,-dx,r-x-w)
                    occ+=max(0,min(u,u3)-max(l,l3))
                else:
                    occ+=clipped(l,u,r-x,-dx,w)
        return occ%2 if phase else r-occ

    @staticmethod
    def grid(g,k):
        x,y,u,z,w,h=g
        row,col=divmod(k,(u-x)//w)
        return x+col*w,y+row*h,w,h

    def tile(self,k):
        if not 0<=k<self.n:
            raise IndexError(k)
        if k<self.nh:
            j=first(self.Y,lambda j:self.prefix(j+1,'horizontal')>k)
            k-=self.prefix(j,'horizontal')
            def prefix(i):
                return sum(o.horizontal*c.before(i) for c,o in self.line(j))
            i=first(self.X,lambda i:prefix(i+1)>k)
            return self.grid(self.macro(i,j).physical(self.a,self.b),k-prefix(i))
        k-=self.nh
        if k<self.nv:
            s=first(self.V,lambda s:self.below(s+1)>k)
            k-=self.below(s)
            r=first(self.U,lambda r:self.before(r+1,s)>k)
            h=self.before(r,s,phase=True)
            v=self.before(s,r,True,True)
            return self.a*r+h,self.b*s-v,self.a,self.b
        k-=self.nv
        for g in self.extra:
            x,y,u,z,w,h=g
            m=(u-x)*(z-y)//(w*h)
            if k<m:
                return self.grid(g,k)
            k-=m
        raise AssertionError(k)


class Optimum:
    """Full optimum for the complementary-corner family, including zero periods."""
    def __init__(self,a,t,p,q):
        if a%2==0 or not 1<=t<=a-2 or min(p,q)<0:
            raise ValueError('Outside the complementary-corner family.')
        r,e=divmod(t,2)
        self.area=(not r or (p>=1 and q>=1 and r<=limit(p,q,e)))
        if self.area:
            self.reader=Reader(a,t,p,q)
            self.W,self.H,self.n=self.reader.W,self.reader.H,self.reader.n
            return
        b=a+2
        self.P=a*b
        m=(a+1)//2
        N,C=m*b,(m+1)*a
        d=r*a
        W=N+d+e*C
        H=C+r*b+e*N
        self.W=W+p*self.P
        self.H=H+q*self.P
        self.grids=[]
        def add(x,y,u,z,horizontal):
            w,h=(b,a) if horizontal else (a,b)
            if x==u or y==z:
                return
            assert 0<=x<u<=self.W and 0<=y<z<=self.H and (u-x)%w==(z-y)%h==0
            self.grids.append((x,y,u,z,w,h))
        top=(r+(1+e)*m-1)*b
        f=r*b
        add(0,0,d,top,0)
        add(0,top,(r-1)*b,top+a,1)
        add(d,0,W-1,f,0)
        add(d,f,d+N,f+C,1)
        if e:
            add(d+N,f,W,f+N,0)
            add(d+C,f+N,W,H,1)
            add(d,f+C,d+C,H,0)
        add(W,0,self.W,C,1)
        add(W,C,self.W,H,0)
        add(0,H,N,self.H,1)
        add(N,H,self.W,self.H,0)
        self.n=self.W*self.H//self.P-1
        assert self.n*self.P==sum((u-x)*(z-y) for x,y,u,z,w,h in self.grids)
    def tile(self,k):
        if not 0<=k<self.n:
            raise IndexError(k)
        if self.area:
            return self.reader.tile(k)
        for g in self.grids:
            x,y,u,z,_,_=g
            n=(u-x)*(z-y)//self.P
            if k<n:
                return Reader.grid(g,k)
            k-=n
        raise AssertionError(k)
