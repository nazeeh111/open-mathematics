"""Glue dense cores and short packet lists at bounded depth.

Only an affirmative construction is claimed. An unsupported count is not
a proof of nonexistence. Run with dense_reader.py and diagonal_packets.py.
"""
from dense_reader import Dense
from dense_sums import first
from diagonal_packets import Panel,Board,Packet
from math import gcd


class Outside(ValueError):pass


class Geometry:
    def __init__(self,a,b,eta,theta,t,p,q):
        self.a,self.b,self.P=a,b,a*b
        self.t,self.p,self.q,self.eta,self.theta=t,p,q,eta,theta
        self.U=eta*pow(b,-1,a)%a
        self.L=-theta*pow(a,-1,b)%b
        self.F=b*self.U
        self.G=a*self.L
        self.W=self.F+a*(t*self.L%b)+p*self.P
        self.H=self.G+b*(t*self.U%a)+q*self.P
        self.n=self.W*self.H//self.P
        assert self.W*self.H%self.P==t


def grid(x,y,u,z,w,h,k):
    assert (u-x)%w==(z-y)%h==0
    return Panel(x,y,u-x,z-y,w,h).tile(k)


class One(Geometry):
    def __init__(self,a,b,s,t):
        L=-s*pow(a,-1,b)%b
        U=s*pow(b,-1,a)%a
        p=t*L//b
        q=t*U//a
        super().__init__(a,b,s,s,t,p,q)
        self.box=Board(self.W,self.H,a,b).panel(Packet(0,0,s,s,t+1))
        assert self.n==self.box.count
    def tile(self,k):return self.box.tile(k)


class Transpose(Geometry):
    def __init__(self,child):
        a=child
        super().__init__(a.b,a.a,-a.theta,-a.eta,a.t,a.q,a.p)
        self.child=child
        assert (self.W,self.H)==(child.H,child.W)
    def tile(self,k):
        x,y,w,h=self.child.tile(k)
        return y,x,h,w


class Extend(Geometry):
    def __init__(self,child,p,q):
        if p<child.p or q<child.q:
            raise Outside("Construction needs more periods.")
        super().__init__(child.a,child.b,child.eta,child.theta,child.t,p,q)
        self.child=child
        W,H=child.W,child.H
        a,b=self.a,self.b
        self.grids=[(W,0,self.W,self.G,b,a),(W,self.G,self.W,H,a,b),
                    (0,H,self.F,self.H,b,a),(self.F,H,self.W,self.H,a,b)]
        assert self.n==child.n+sum((u-x)*(z-y)//self.P for x,y,u,z,_,_ in self.grids)
    def tile(self,k):
        if not 0<=k<self.n:raise IndexError(k)
        if k<self.child.n:return self.child.tile(k)
        k-=self.child.n
        for x,y,u,z,w,h in self.grids:
            n=(u-x)*(z-y)//self.P
            if k<n:return grid(x,y,u,z,w,h,k)
            k-=n
        raise ArithmeticError


class Cut(Geometry):
    def __init__(self,terms):
        self.terms=sorted(terms,key=lambda z:-z[1].p)
        child=self.terms[0][1]
        self.count=sum(n for n,c in terms)
        a,b=child.a,child.b
        t=sum(n*c.t for n,c in terms)
        eta,theta=child.eta,-child.theta
        U=eta*pow(b,-1,a)%a
        L=-theta*pow(a,-1,b)%b
        assert all(n>0 and (c.a,c.b,c.eta,c.theta)==(a,b,eta,-theta) for n,c in terms)
        p=sum(n*(c.t*L%b) for n,c in terms)//b+child.p+1
        q=sum(n*((c.t*U%a)+(c.q+1)*a) for n,c in terms)//a
        super().__init__(a,b,eta,theta,t,p,q)
        self.X0=self.F+self.P*(child.p+1)
        assert self.prefix(self.count)==self.n

    def point(self,i):
        x,y,waste=0,0,0
        X=self.X0
        selected=None
        for n,c in self.terms:
            if not i:break
            j=min(n,i)
            X+=j*self.a*(c.t*self.L%self.b)
            x=X-self.F-(c.p+1)*self.P
            y+=j*(self.b*(c.t*self.U%self.a)+(c.q+1)*self.P)
            waste+=j*c.t
            i-=j
            selected=c
        return x,y,X,y+self.G,waste,selected

    def prefix(self,i):
        x,y,X,Y,t,_=self.point(i)
        return (x*self.H+(X-x)*Y-t)//self.P

    def tile(self,k):
        if not 0<=k<self.n:raise IndexError(k)
        i=first(self.count+1,lambda j:self.prefix(j)>k)
        a,b=self.a,self.b
        if not i:return grid(0,0,self.X0,self.G,b,a,k)
        k-=self.prefix(i-1)
        x0,_,X0,Y0,_,_=self.point(i-1)
        x,y,X,Y,_,c=self.point(i)
        assert X0-x==c.W and y-Y0==c.H
        for l,d,r,t,w,h in [(x0,Y0,x,self.H,a,b),(X0,0,X,y,a,b),(x,y,X,Y,b,a)]:
            n=(r-l)*(t-d)//(a*b)
            if k<n:return grid(l,d,r,t,w,h,k)
            k-=n
        u,v,w,h=c.tile(k)
        return u+x,v+Y0,w,h


def stack(terms):
    if len(terms)==1 and terms[0][0]==1:return terms[0][1]
    return Cut([(n,Cut([(1,c)])) for n,c in terms])


def row(terms):
    return Transpose(stack([(n,Transpose(c)) for n,c in terms]))


def residual(a,b,s,k,t,J):
    """Split into rows of at most J packets. Only the final one may be short."""
    def one_row(v):
        n,x=divmod(v,k)
        terms=[]
        if n:terms.append((n,One(a,b,s,k)))
        if x:terms.append((1,One(a,b,s,x)))
        return row(terms)
    full,last=divmod(t,k*J)
    terms=[]
    if full:terms.append((full,one_row(k*J)))
    if last:terms.append((1,one_row(last)))
    return stack(terms)


def core_or_residual(k,L,H,c,d,t,p,q):
    a,b=k*H-d,k*L-c
    s=L*d-H*c
    if min(p,q)<0:raise Outside("Sign adjustment exceeds the period counts.")
    simple=One(a,b,s,t)
    if simple.p<=p and simple.q<=q:return simple
    u,v=(p+3)//(2*(k-1))-1,(q+3)//(2*(k-1))-1
    if min(u,v)>0 and t==k*(2*k*k*u*v-k*(u+v)+1)+2:
        return Dense(k,u,v,L,H,c,d)
    r=k-1
    M=p//(2*r)-1
    if M<1:raise Outside("Insufficient period count for this construction.")
    den=k*k*(2*k*M-1)
    N=max(0,(t-2-k+k*k*M)//den)
    terms=[]
    if N:
        base=Dense(k,M,N,L,H,c,d)
        terms.append((1,base))
        t-=base.t
    if t:
        J=(p-5)//3
        terms.append((1,residual(a,b,s,k,t,J)))
    result=stack(terms)
    if result.p>p or result.q>q:raise Outside("Insufficient reserved periods.")
    return result


def construct(k,L,H,c,d,t,p,q,eta=None,theta=None):
    if any(type(v)!=int for v in (k,L,H,c,d,t,p,q)) or k<3 or min(L,H,c,d,t)<=0 or min(p,q)<0:
        raise ValueError("Invalid parameters.")
    a,b=k*H-d,k*L-c
    s=L*d-H*c
    if abs(s)!=1 or t>=min(a,b)-1 or t*c>=b or t*d>=a or c>=L or d>=H:
        raise ValueError("Bad determinant, displacement or residue range.")
    if eta is None:eta=s
    if theta is None:theta=s
    if any(type(v)!=int or v not in (-1,1) for v in (eta,theta)):
        raise ValueError("Signs required.")
    extra=int(eta!=s)+int(theta!=s)
    try:
        z=core_or_residual(k,L,H,c,d,t,p-extra,q-extra)
    except Outside:
        z=Transpose(core_or_residual(k,H,L,d,c,t,q-extra,p-extra))
    if theta!=s:z=Cut([(1,z)])
    if eta!=s:z=Transpose(Cut([(1,Transpose(z))]))
    return Extend(z,p,q)


def recognized(A,B,a,b):
    """Try all axis orders and return a reader for an admitted physical instance."""
    if any(type(v)!=int or v<=0 for v in (A,B,a,b)):raise ValueError("Positive lengths required.")
    g=gcd(a,b)
    for flags in range(4):
        try:
            o=Board(A,B,a,b,flags)
        except ValueError:continue
        s=o.small
        L=-s*pow(o.a,-1,o.b)%o.b
        H=s*pow(o.b,-1,o.a)%o.a
        k=(o.b+L-1)//L
        c=k*L-o.b
        d=k*H-o.a
        try:
            R=construct(k,L,H,c,d,o.t,o.p,o.q,o.eta,o.theta)
        except ValueError:continue
        if (R.W,R.H,R.n)!=(o.W,o.H,o.N):raise ArithmeticError
        return R,g,flags
    raise Outside("No packing certified by this construction.")


def read(A,B,a,b,n,index):
    R,g,flags=recognized(A,B,a,b)
    if type(n)!=int or type(index)!=int or not 0<=index<n<=R.n:raise ValueError("Invalid count or index.")
    x,y,w,h=R.tile(index)
    if flags&2:x,y,w,h=y,x,h,w
    return tuple(z*g for z in (x,y,w,h))
