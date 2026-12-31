"""Constant-time access to each row of the new same-sign strip.
Reader.tile(index) returns zero-based physical tiles x,y,w,h. All arithmetic
is integer. Reader covers p=1, q=1, p=2, and extensions, where in the
negative case the two period counts are first interchanged. Only tile
queries in the additional framed subrectangle require diagonal_reader.py.
"""
from dataclasses import dataclass

def parameters(a,t,p,q,low=False):
    if a%2!=1 or not 1<=t<=a-2 or min(p,q)<0:
        raise ValueError('Outside the same-sign family')
    b=a+2
    if low:p,q,d,s,f=q,p,b,a,-1
    else:d,s,f=a,b,1
    e=t%2
    X,Y=2*p+3-e,2*q+1+e
    U,V=(s*X+1-t)//2,(d*Y+t-1)//2
    W,H=d*U+f,s*V+f
    return (H,W) if low else (W,H)

def threshold(t):
    r,e=divmod(t,2)
    if e:return 1 if t==1 else None
    return r+int(r%2==0)

def wide_count(t):
    return (t+1)//2 if t%2 else t-1

def decide(a,t,p,q,low=False):
    """Area floor. None means inconclusive. Period counts are in original order."""
    parameters(a,t,p,q,low)
    if low:p,q=q,p
    if not p or not q:return False
    k=threshold(t)
    if k is not None and q>=k:return True
    if p==1:return False
    if not t%2 and t>=4 and q>=seven_height(t):return True
    if p==2:return bool(t%2 and t<=4*q-1)
    if t%2 and t<=4*q-1:return True
    if p>=wide_count(t):return True
    if q==1:return False
    n=2*p-1-t%2
    e=t%2
    if t>n*(2*q-1+e)+1:return False
    if frame_applies(t,p,q):return True
    return None

def seven_height(t):
    if t==2:return 1
    if t==4:return 2
    m,r=divmod(t-6,12)
    return 2*m+2+r//4

SEVEN_CYCLE=(
    ('--ABA--',(8,4,2),(3,4,5)),
    ('-ABABU-',(15,9,7,5,5),(8,7,6,5,5)),
    ('--ABA--',(14,10,6),(9,10,11)),
    ('-UBABA-',(15,15,13,11,5),(15,15,14,13,12)))
SEVEN_END={
    4:(
        ('--A----',(4,),(3,)),
        ('----A--',(2,),(4,)),
        ('--UBUBU',(4,4,4,4,4),(4,4,4,4,4)),
    ),
    6:(
        ('--ABA--',(6,4,2),(3,4,5)),
        ('---A-BU',(5,6,6),(6,5,5)),
        ('--UBU--',(6,6,6),(6,6,6)),
    ),
    8:(
        ('--ABA--',(6,4,2),(3,4,5)),
        ('A-BA---',(0,7,5),(8,7,6)),
        ('U--BUBU',(0,8,8,8,8),(8,6,6,8,8)),
    ),
    10:(
        ('--ABA--',(6,4,2),(3,4,5)),
        ('---A---',(5,),(6,)),
        ('-AB--U-',(9,7,1),(7,8,8)),
        ('--A-BA-',(8,9,1),(10,9,8)),
        ('-UBU-BU',(9,9,9,10,10),(10,10,10,8,8)),
    ),
    12:(
        ('--ABA--',(8,4,2),(3,4,5)),
        ('A-BABU-',(0,9,7,5,5),(8,7,6,5,5)),
        ('U--BA--',(0,10,6),(8,8,9)),
        ('A---BA-',(0,11,5),(12,11,10)),
        ('U----BU',(0,12,12),(12,10,10)),
    ),
    14:(
        ('--ABA--',(8,4,2),(3,4,5)),
        ('-ABABU-',(13,9,7,5,5),(8,7,6,5,5)),
        ('--ABA--',(12,10,0),(9,10,11)),
        ('-UB-U--',(11,11,0),(11,11,11)),
        ('--ATA--',(10,10,6),(11,11,11)),
        ('-A--BA-',(11,13,5),(14,13,12)),
        ('-UBU-BU',(13,13,13,14,14),(14,14,14,12,12)),
    ),
    16:(
        ('--ABA--',(8,4,2),(3,4,5)),
        ('-ABABU-',(15,9,7,5,5),(8,7,6,5,5)),
        ('-U-BA--',(15,10,6),(8,8,9)),
        ('--A-BA-',(14,11,5),(12,11,10)),
        ('---A---',(13,),(13,)),
        ('A--BA--',(0,16,12),(16,15,14)),
        ('U-B-UBU',(0,15,16,16,16),(16,14,14,16,16)),
    ),
}

def seven_row(t,j):
    if j==0:return [(2,'U',0,2),(3,'B',0,2),(6,'U',-t,0)]
    if j==1:
        return [(0,'U',0,3),(1,'B',0,3),(3,'A',-3,2),
                (4,'B',-1,1),(6,'A',-t,0)]
    m=max(0,(t-6)//12)
    c=min(m,(j-2)//4)
    d=12*c
    u=j-2-4*c
    table=SEVEN_CYCLE if c<m else SEVEN_END[t-d]
    pattern,ks,ls=table[u]
    cols=[i for i,x in enumerate(pattern) if x!='-']
    assert len(cols)==len(ks)==len(ls)
    items=[]
    for i,k,l in zip(cols,ks,ls):
        if k:k+=d
        if c and u==0 and i==4:k=d
        items.append((i,pattern[i],-k,l+d))
    return items

def seven_tags(t,j):
    if j==0:return []
    if j==1:return [(2,0),(4,0),(6,-t),(7,1-t)]
    c=min(max(0,(t-6)//12),(j-2)//4)
    d=12*c
    r=d if c else 2
    E={(0,0),(3,-d-3),(4,-r),(5,1-r)}
    for z in range(2+4*c,j):
        for i,a,K,L in seven_row(t,z):
            h=int(a in 'BT')
            E^={(i,K+h),(i+1,K+1-h)}
    return sorted(E)

# Each displayed row is (pattern, values of -K, values of L).
INITIAL=(('U-B--U',(0,1,None),(2,2,0)),
         ('A--B-A',(0,2,None),(2,1,0)),
         ('UB-A--',(0,0,3),(2,2,3)))
CYCLE=(('--ABU-',(6,4,4),(4,3,3)),
       ('-ABA--',(11,7,5),(5,6,7)),
       ('--ABA-',(10,8,4),(10,9,8)),
       ('-UBA--',(11,11,9),(10,10,11)))
FINAL={
    3:(('---UBU',(3,3,3),(3,3,3)),),
    5:(('--A---',(4,),(4,)),
       ('-A----',(5,),(5,)),
       ('-UBUBU',(5,5,5,5,5),(5,5,5,5,5))),
    7:(('--A-BU',(4,7,7),(4,3,3)),
       ('A-B--A',(0,5,7),(5,6,7)),
       ('U--B-U',(0,6,7),(5,5,7))),
    9:(('--A---',(4,),(4,)),
       ('-AB--U',(9,5,9),(5,6,6)),
       ('--AB-A',(8,6,9),(8,7,6)),
       ('-UBA--',(9,9,7),(8,8,9)),
       ('---UBU',(9,9,9),(9,9,9)))}

def oddrow(t,j):
    cycles=(t-3)//8
    if j<3:
        pattern,ks,ls=INITIAL[j]
        shift=0
    else:
        block,slot=divmod(j-3,4)
        if block<cycles:
            pattern,ks,ls=CYCLE[slot]
        else:
            block=cycles
            pattern,ks,ls=FINAL[t-8*cycles][j-3-4*cycles]
        shift=8*block
    return [(i,c,-(t if x is None else x+shift if x else 0),y+shift)
            for (i,c),x,y in zip([(i,c) for i,c in enumerate(pattern) if c!='-'],ks,ls)]

def oddtags(t,j):
    if j<3:
        return [[],[(0,0),(1,1),(2,0),(3,-1),(5,-t),(6,1-t)],
                [(2,0),(4,-2)]][j]
    block=min((j-3)//4,(t-3)//8)
    y=3+4*block
    flips={(0,0),(3,-3-8*block)}
    for r in range(y,j):
        for i,c,k,l in oddrow(t,r):
            h=int(c=='B')
            flips^={(i,k+h),(i+1,k+1-h)}
    return sorted(flips)

def row(t,j):
    """Each record gives a column, type and labels K,L in this order."""
    if t%2 and t>1:return oddrow(t,j)
    if t==1:
        return [[(0,'U',0,0)],
                [(0,'A',0,0),(2,'B',-1,1),(3,'U',-1,1)],
                [(0,'U',0,0),(1,'B',0,0),(3,'A',-1,1)],
                [(3,'U',-1,1)]][j]
    a0=t if t%4==2 else t-2
    if j==0:return [(0,'U',0,2),(1,'B',0,2),(4,'U',-t,0)]
    if j<a0:
        if j%4==1:
            l=(0,'A',0,j+1) if j==a0-1 else (1,'A',-j-2,j+1)
            r=(4,'A',-t,j-1) if j==1 else (3,'A',-j+2,j-1)
            return [l,(2,'B',-j,j),r]
        if j%4==3:return [(1,'U',-j,j),(2,'B',-j,j),(3,'U',-j,j)]
        return [(2,'A',-j,j+(1 if j%4==2 else -1))]
    if a0==t:return [(0,'U',0,t),(3,'B',-t,t-2),(4,'U',-t,t-2)]
    return [[(0,'U',0,a0)],[(2,'A',-a0,a0)],[(4,'U',-t,a0)],
            [(0,'A',0,t),(2,'B',1-t,t-1),(4,'A',-t,a0)],
            [(0,'U',0,t),(3,'B',-t,t),(4,'U',-t,t)]][j-a0]

def tags(t,j):
    """Endpoint toggles for G_j(x), the vertical bit after the first j rows."""
    if t%2 and t>1:return oddtags(t,j)
    if t==1:
        z=set()
        for k in range(j):
            for i,c,u,v in row(t,k):
                h=int(c=='B')
                z^={(i,u+h),(i+1,u+1-h)}
        return sorted(z)
    n=t if t%4==2 else t-2
    l,r=(0,0),(5,1-t)
    if j==0:return []
    if j==1:return [l,(2,0),(4,-t),r]
    if j<n:
        if j%4==2:return [l,(1,-j-1),(2,-j),(3,1-j)]
        if j%4==3:return [l,(1,-j)]
        if j%4==0:return [l,(4,2-j)]
        return [l,(2,1-j),(3,2-j),(4,3-j)]
    if j==n:return [(1,1),(3,1-n)]
    if n==t:return [l,r]
    return [[l,(3,1-n)],[l,(2,-n)],[l,(2,-n),(4,-t),r],
            [(1,1),(3,1-t)],[l,r]][j-n-1]

def column(t,i):
    if i==0:return [(0,'U',0,0),(1,'A',0,0),(2,'U',0,0)]
    def records(spec):
        return [(j,c,-k,k) for j,c,k in spec]
    if t%2==0:
        n=i//2
        if i%4==0:return records([(0,'U',n),(1,'A',n),(2,'U',n)])
        return records([(3-i%4,'B',(i+1)//2 if i%4==3 else n)])
    if i==t+2:
        s=int(t%4==1)
        return [(j+s,c,-t,t-1+s) for j,c in enumerate('UAU')]
    if i==t+1 and t%4==3:return [(2,'B',-t,t-1)]
    if i%4==3:return records([(0,'B',i-1),(2,'A',i),(3,'U',i)])
    if i%4==0:return records([(0,'U',i-2),(1,'A',i-2),(3,'B',i-1)])
    return records([(3-i%4,'B',1 if i==2 else i-1)])

def widetags(t,i):
    if not i:return []
    if i==(t+3 if t%2 else 2*t+1):return [(0,0),(3+t%2,t-1)]
    if t%2 and i==t+2 and t%4==3:
        return [(0,0),(0,t-1),(3,t-2),(4,t-1)]
    if t%2 and i%4==0:return [(0,0),(0,i-2),(2,i-2),(4,i-2)]
    if t%2:k=i-2
    else:k=i//2-(i%4 in (1,2))
    return [(0,0),((-i)%4,k)]

@dataclass(frozen=True)
class Grid:
    x:int
    y:int
    u:int
    z:int
    w:int
    h:int

    @property
    def count(self):
        return ((self.u-self.x)//self.w)*((self.z-self.y)//self.h)
    def at(self,k):
        i,j=divmod(k,(self.u-self.x)//self.w)
        return self.x+j*self.w,self.y+i*self.h,self.w,self.h

class Reader:
    def __init__(self,a,t,p,q,low=False):
        self.W,self.H=parameters(a,t,p,q,low)
        self.t,self.low=t,low
        if low:p,q=q,p
        q0=threshold(t)
        p0=1
        if q0 is None:
            p0,q0=2,(t+4)//4
        self.seven=False
        if t>=4 and not t%2 and p>=2 and q0>q and q>=seven_height(t):
            p0,q0,self.seven=2,seven_height(t),True
        self.wide=False
        if (p<p0 or q<q0) and p>=wide_count(t):
            p0,q0,self.wide=wide_count(t),1,True
        if p<p0 or q<q0:
            raise ValueError('Outside this construction')
        self.d,self.s,self.f=(a+2,a,-1) if low else (a,a+2,1)
        d,s,f=self.d,self.s,self.f
        self.X,self.Y=X,Y=2*p0+3-t%2,2*q0+1+t%2
        self.U,self.V=U,V=(s*X+1-t)//2,(d*Y+t-1)//2
        w0,h0=d*U+f,s*V+f
        W,H=(self.H,self.W) if low else (self.W,self.H)
        self.extra=[]
        if p>p0:
            k=d*((s-1)//2)
            self.extra+=[Grid(w0,0,W,k,s,d),Grid(w0,k,W,h0,d,s)]
        if q>q0:
            k=s*((d+1)//2)
            self.extra+=[Grid(0,h0,k,H,s,d),Grid(k,h0,W,H,d,s)]
        self.n=(W*H-t)//(d*s)
        self.core=(w0*h0-t)//(d*s)
        assert self.core+sum(g.count for g in self.extra)==self.n
        self.groups=[]
        self.count=0
        # One range per residue class away from the ends.
        last=X-1 if self.wide else Y
        for j in range(min(12,last+1)):self.add(j,1)
        for j in range(12,min(16,last-11)):self.add(j,1+(last-12-j)//4)
        for j in range(max(12,last-11),last+1):self.add(j,1)
        assert self.count==self.core

    def blocks(self,j):
        out=[]
        if not 0<=j<self.Y:return out
        for i,c,k,l in (seven_row(self.t,j) if self.seven else row(self.t,j)):
            h,v=int(c in 'BT'),int(c in 'UB')
            x,y=self.s*i+k+h,self.d*j+l+v-1
            assert x%2==y%2==0
            x//=2;y//=2
            u=x+(self.s+1)//2-h
            z=y+(self.d+1)//2-v
            assert 0<=x<u<=self.U and 0<=y<z<=self.V
            out.append((x,y,u,z,h,v))
        return out

    def profile(self,j):
        return [(self.s*i+k)//2 for i,k in (seven_tags(self.t,j) if self.seven else tags(self.t,j))]

    def slab(self,j):
        lo=self.d*j//2
        hi=self.V if j==self.Y else self.d*(j+1)//2
        return lo,hi

    def wideblocks(self,i):
        if i<0:return []
        out=[]
        for j,c,k,l in column(self.t,i):
            h,v=int(c in 'BT'),int(c in 'UB')
            x,y=self.s*i+k+h,self.d*j+l+v-1
            assert x%2==y%2==0
            x//=2;y//=2
            u=x+(self.s+1)//2-h
            z=y+(self.d+1)//2-v
            assert 0<=x<u<=self.U and 0<=y<z<=self.V
            out.append((x,y,u,z,h,v))
        return out

    def widegrids(self,i):
        d,s,f=self.d,self.s,self.f
        here=self.wideblocks(i)
        for x,y,u,z,h,v in here:
            yield Grid(d*x+f*h,s*y+f*(1-v),d*u+f*(1-h),s*z+f*v,s,d)
        lo=max(0,(s*i+1-self.t)//2)
        hi=(s*(i+1)+1-self.t)//2
        gs=self.wideblocks(i-1)+here
        xs=sorted({lo,hi}|{c for g in gs for c in (g[0],g[2]) if lo<c<hi})
        profile=[(d*j+k)//2 for j,k in widetags(self.t,i)]
        for x,u in zip(xs,xs[1:]):
            active=[g for g in gs if g[0]<=x<g[2]]
            ys=sorted({0,self.V,*profile}|{c for g in active for c in (g[1],g[3])})
            for y,z in zip(ys,ys[1:]):
                if any(g[1]<=y<g[3] for g in active):continue
                v=1^sum(g[3]<=y for g in active)%2
                h=sum(b<=y for b in profile)%2
                yield Grid(d*x+f*h,s*y+f*(1-v),d*u+f*h,s*z+f*(1-v),d,s)

    def grids(self,j):
        if self.wide:
            yield from self.widegrids(j)
            return
        d,s,f=self.d,self.s,self.f
        here=self.blocks(j)
        for x,y,u,z,h,v in here:
            yield Grid(d*x+f*h,s*y+f*(1-v),d*u+f*(1-h),s*z+f*v,s,d)
        lo,hi=self.slab(j)
        gs=self.blocks(j-1)+here
        ys=sorted({lo,hi}|{c for g in gs for c in (g[1],g[3]) if lo<c<hi})
        profile=self.profile(j)
        for y,z in zip(ys,ys[1:]):
            active=[g for g in gs if g[1]<=y<g[3]]
            xs=sorted({0,self.U,*profile}|{c for g in active for c in (g[0],g[2])})
            for x,u in zip(xs,xs[1:]):
                if any(g[0]<=x<g[2] for g in active):continue
                h=sum(g[2]<=x for g in active)%2
                v=1^sum(b<=x for b in profile)%2
                yield Grid(d*x+f*h,s*y+f*(1-v),d*u+f*h,s*z+f*(1-v),d,s)

    def add(self,j,length):
        c=sum(g.count for g in self.grids(j))
        delta=sum(g.count for g in self.grids(j+4))-c if length>1 else 0
        self.groups.append((j,length,c,delta,self.count))
        self.count+=length*c+delta*(length*(length-1)//2)

    def tile(self,index):
        if not 0<=index<self.n:raise IndexError(index)
        if index>=self.core:
            gs=self.extra
            k=index-self.core
        else:
            j,n,c,delta,base=next(g for g in reversed(self.groups) if g[-1]<=index)
            def before(i):return base+i*c+delta*(i*(i-1)//2)
            lo=0;hi=n
            while lo+1<hi:
                m=(lo+hi)//2
                if before(m)<=index:lo=m
                else:hi=m
            gs=self.grids(j+4*lo)
            k=index-before(lo)
        for g in gs:
            if k<g.count:
                x,y,w,h=g.at(k)
                return (y,x,h,w) if self.low else (x,y,w,h)
            k-=g.count
        raise AssertionError('bad rank')

def shortfall(W,H,a,b,t,p,q,negative):
    """Same-sign specialization of the companion below-area construction."""
    if min(p,q)<=0:raise ValueError('Two fillings in each direction required')
    # For the negative sign use the inner-five-grid case in a suitable order.
    turn=negative and t%2
    if turn:a,b,W,H,p,q=b,a,H,W,q,p
    P=a*b
    F=b*((-pow(b,-1,a))%a)
    G=P-1-F
    D=a*((-t*pow(a,-1,b))%b)
    E=P-t-D
    out=[]
    def box(x,y,w,h,u,v):
        if not (0<=x<=x+w<=W and 0<=y<=y+h<=H and not w%u and not h%v):
            raise ArithmeticError('Bad grid coordinates')
        if not w*h:return
        for g in out:
            if max(x,g.x)<min(x+w,g.u) and max(y,g.y)<min(y+h,g.z):
                raise ArithmeticError('Overlapping grids')
        out.append(Grid(x,y,x+w,y+h,u,v))
    if not negative:
        x,y=W-P+D,H-P+E
        box(0,0,x,y,b,a)
        box(x,0,W-x,y-1,a,b)
        box(0,y,x-1,H-y,a,b)
        box(x,y,W-x,H-y,a,b)
    else:
        assert D<min(F,P-F)
        R,S=P-D,F+1
        box(0,0,F+P,G,b,a)
        box(0,G,D,H-G,a,b)
        box(F+P,0,W-F-P,P+E,a,b)
        box(D,P+E,F+p*P,G+(q-1)*P,b,a)
        box(D,G,F,P,b,a)
        box(D,G+P+1,R,S+E-P-1,a,b)
        box(D+F,G,R,E,a,b)
        box(D+R,G+E,F,S,b,a)
        box(D+F,G+E,R-F-1,P-E,a,b)
    if sum(g.count for g in out)!=W*H//P-1:raise ArithmeticError('Wrong total')
    if turn:return [Grid(g.y,g.x,g.z,g.u,g.h,g.w) for g in out]
    return out


class Framed:
    """Theorem 1.2. Four grids surrounding the complementary-residue packing.

    Construction of the four grids and the decision use this file alone.
    Reading a child tile delegates to the separately published diagonal_reader.
    """
    def __init__(self,a,t,p,q,low):
        self.W,self.H=parameters(a,t,p,q,low)
        self.n=self.W*self.H//(a*(a+2))
        self.child_args=(a,t,p-1,q-1)
        self.child=None
        d,s=(a+2,a) if low else (a,a+2)
        W,H=(self.H,self.W) if low else (self.W,self.H)
        D=d*(((2-t%2)*s-t)//2)
        C=d*((s-1)//2)
        outer=[Grid(0,0,W-D,C,s,d),Grid(D,H-C,W,H,s,d),
               Grid(0,C,D,H,d,s),Grid(W-D,0,W,H-C,d,s)]
        if low:
            outer=[Grid(g.y,g.x,g.z,g.u,g.h,g.w) for g in outer]
            D,C=C,D
        self.outer=outer
        self.offset=D,C
        self.inner_width=self.W-2*D
        self.inner_height=self.H-2*C
        self.child_n=(self.inner_width*self.inner_height-t)//(a*(a+2))
        assert self.n==self.child_n+sum(g.count for g in self.outer)

    def tile(self,k):
        if not 0<=k<self.n:raise IndexError(k)
        for g in self.outer:
            if k<g.count:return g.at(k)
            k-=g.count
        if self.child is None:
            try:from diagonal_reader import Reader as Diagonal
            except ImportError as exc:
                raise ImportError('For a tile inside the framed rectangle use the companion diagonal_reader.py and diagonal_template.py') from exc
            self.child=Diagonal(*self.child_args)
            assert (self.child.W,self.child.H,self.child.n)==(self.inner_width,self.inner_height,self.child_n)
        x,y,w,h=self.child.tile(k)
        return self.offset[0]+x,self.offset[1]+y,w,h

def frame_applies(t,p,q):
    if min(p,q)<2:return False
    x,y=p-1,q-1
    return t//2<=2*x*y+((x%2)*(y%2) if t%2 else 2-x-y-(x+y)%2)

class Pallet:
    """Normalize a five-integer instance. tile(k) uses original length units."""
    def __init__(self,A,B,a0,b0):
        from math import gcd
        if any(type(x)!=int or x<=0 for x in (A,B,a0,b0)):
            raise ValueError('Four positive integral side lengths required')
        g=self.scale=gcd(a0,b0)
        a,b=sorted((a0//g,b0//g))
        if a<3 or not a%2 or b!=a+2:
            raise ValueError('Reduced tile lengths must be odd and differ by two')
        for swap,W,H in [(False,A//g,B//g),(True,B//g,A//g)]:
            t=W*H%(a*b)
            if not 1<=t<=a-2:continue
            for negative in (False,True):
                w,h=parameters(a,t,0,0,negative)
                p,x=divmod(W-w,a*b)
                q,y=divmod(H-h,a*b)
                if x or y or min(p,q)<0:continue
                self.swap=swap
                self.normalized=W,H,a,b,t,p,q,negative
                self.area=W*H//(a*b)
                self.attained=decide(a,t,p,q,negative)
                self.layout=None
                self.other=[]
                if self.attained:
                    try:self.layout=Reader(a,t,p,q,negative)
                    except ValueError:
                        if not frame_applies(t,p,q):raise
                        self.layout=Framed(a,t,p,q,negative)
                    self.certified=self.area
                elif p and q:
                    self.other=shortfall(W,H,a,b,t,p,q,negative)
                    self.certified=self.area-1
                else:self.certified=0
                return
        raise ValueError('Residues or filling sums outside the stated family')

    def fits(self,n):
        if type(n)!=int or n<1:raise ValueError('Positive integer count required')
        if n>self.area:return False
        if n<=self.certified:return True
        if n==self.area:return self.attained
        return None

    def tile(self,index):
        if type(index)!=int or not 0<=index<self.certified:raise IndexError(index)
        if self.layout:
            x,y,w,h=self.layout.tile(index)
        else:
            for g in self.other:
                if index<g.count:
                    x,y,w,h=g.at(index)
                    break
                index-=g.count
            else:raise IndexError(index)
        if self.swap:x,y,w,h=y,x,h,w
        return tuple(v*self.scale for v in (x,y,w,h))

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    def number(s):
        return int(s,0) if s.lower().startswith(('0x','0b')) else int(s)
    for x in ('A','B','a','b','n'):
        parser.add_argument(x,type=number,help='decimal, 0b binary or 0x hexadecimal')
    parser.add_argument('--index',type=number,help='Zero-based tile rank')
    parser.add_argument('--binary-output',action='store_true',help='Print coordinates in base two')
    args=parser.parse_args()
    try:
        pallet=Pallet(args.A,args.B,args.a,args.b)
        answer=pallet.fits(args.n)
    except ValueError as exc:parser.error(str(exc))
    print({True:'fits',False:'impossible',None:'inconclusive'}[answer])
    if args.index is not None:
        if not answer or not 0<=args.index<args.n:
            parser.error('Index must refer to a certified requested tile')
        tile=pallet.tile(args.index)
        print(*(map(bin,tile) if args.binary_output else tile))
