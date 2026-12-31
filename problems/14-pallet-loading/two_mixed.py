"""Constant-description two-class construction, independent of several_residues.

Use reduced, ordered sides W,H,a,b. For a tied minimum specify the desired
branch by signs, each ±1. A sign of +1 means W,H equal (2,S) modulo a
on the first axis and (-S,-2) modulo b on the second. Returns a decision
for the area bound and a compact realization when proved attainable.
"""
from dataclasses import dataclass
from math import gcd

def require(test,msg):
    if not test:raise ValueError(msg)

def turns(W,a,b):
    return (W-b*(W*pow(b,-1,a)%a))//(a*b)

@dataclass(frozen=True)
class Layout:
    W:int
    H:int
    a:int
    b:int
    sign:int
    d:int
    n:int
    w:int
    h:int
    pad_x:int
    pad_y:int
    full:int
    u:int
    v:int

    @property
    def degree(self):return 2//self.d

    @property
    def count(self):return self.W*self.H//(self.a*self.b)

    @property
    def horizontal(self):
        g,k=self.pad_x,self.pad_y
        return (self.degree*(self.n*self.w*self.h+g*self.a*self.w+k*self.b*self.h)
                +self.full*self.a*self.b)

    def _bands(self):
        # Tuples give orders and whether to reflect in x.
        if self.degree==1:return [(self.n,False)]
        if self.u*self.v==0:return [(self.n,self.v==0)]
        return [(self.u+1,True),(self.v+1,False)]

    def _cell(self,i,j):
        """Physical envelope and orientation for one core position."""
        a,b,w,h,d=self.a,self.b,self.w,self.h,self.sign*self.d
        t=self.degree
        x=a*w*j
        y=b*h*i
        for size,flip in self._bands():
            if i>=size and j>=size:
                i-=size
                j-=size
                continue
            if i>=size:return x,y-d*t,False
            if j>=size:return x+d*t,y,False
            reflect=lambda z:size-1-z if flip else z
            cols=[reflect((i+e)%size) for e in range(t)]
            rows=[(reflect(j)-e)%size for e in range(t)]
            return (x+d*sum(z<j for z in cols),y-d*sum(z<i for z in rows),j in cols)
        raise RuntimeError('unreachable')

    def tile(self,rank):
        if type(rank)!=int or not 0<=rank<self.count:raise IndexError(rank)
        a,b,w,h,n,r=self.a,self.b,self.w,self.h,self.n,self.degree
        area=a*b
        g,k=self.pad_x,self.pad_y
        def at(x,y,W,isH,rk):
            u,v=(b,a) if isH else (a,b)
            row,col=divmod(rk,W//u)
            return x+col*u,y+row*v,u,v
        if rank<n*n*w*h:
            cell,rem=divmod(rank,w*h)
            i,j=divmod(cell,n)
            x,y,isH=self._cell(i,j)
            return at(x,y,b*h if isH else a*w,isH,rem)
        rank-=n*n*w*h
        W0,H0=self.W-g*area,self.H-k*area
        strips=[(W0,0,g*area,r*a*w,True),(W0,r*a*w,g*area,H0-r*a*w,False),
                (0,H0,r*b*h,k*area,True),(r*b*h,H0,W0-r*b*h,k*area,False)]
        for x,y,W,H,isH in strips:
            s=W*H//area
            if rank<s:return at(x,y,W,isH,rank)
            rank-=s
        square,rem=divmod(rank,area)
        j,i=divmod(square,g)
        return at(W0+i*area,H0+j*area,area,square<self.full,rem)

def solve(W,H,a,b,mixed=None,horizontal=None,signs=None):
    """Return (True,layout), (False,None) or (None,None) for inconclusive.
    Full decision if at least one wall has a unique representation.
    Outside that range a nonnegative padding and a prescribed orientation
    in the constructed range still give a positive certificate.
    """
    require(all(type(z)==int and z>0 for z in (W,H,a,b)) and gcd(a,b)==1
            and min(a,b)>2,'positive reduced dimensions with a,b>2 required')
    N,A=divmod(W*H,a*b)
    S=A//2
    require(N and 0<A==2*S and S+2<=min(a,b),'positive two-class tight area required')
    # The residues 2 and -2 coincide modulo four. Each sign must
    # match the complete pair of wall residues, even at strict minima.
    def matches(s,t):
        return (W-2*s)%a==(H-s*S)%a==(W+t*S)%b==(H+2*t)%b==0
    if signs is None:
        require(S+2<min(a,b),'provide signs at a tie')
        choices=[(s,t) for s in (1,-1) for t in (1,-1) if matches(s,t)]
        require(len(choices)==1,'no unique pair of minimizing products')
        sigma,tau=choices[0]
    else:
        sigma,tau=signs
        require(all(type(z)==int and z in (-1,1) for z in (sigma,tau))
                and matches(sigma,tau),
                'this branch lacks the required equal minimizing products')
    if horizontal is not None: require(type(horizontal)==int,'integer orientation total required')
    p,q=turns(W,a,b),turns(H,a,b)
    if min(p,q)<0:return False,None
    no=False if min(p,q)==0 else None
    if mixed is not None:
        require(len(mixed)==2 and all(len(r)==2 for r in mixed)
                and all(type(x)==int for row in mixed for x in row),'integer 2 by 2 table required')
        (u,v),(j,i)=mixed
        if min(u,v)<0 or u!=i or v!=j or u+v!=S:return False,None
    if horizontal is not None and not 0<=horizontal<=N:return False,None
    if sigma!=tau:return no,None
    U=pow(b,-1,a)
    Z=(b*U-1)//a
    d=1 if 2*(sigma*U%a)<a else 2
    w,h=sigma*d*Z%b,sigma*d*U%a
    # Double the quantities in the theorem so all arithmetic stays integral.
    X,Y=(W-sigma*2)//a,(H+sigma*2)//b
    n2=2*(S+2)//d
    g2,rx=divmod(2*X-n2*w,b)
    k2,ry=divmod(2*Y-n2*h,a)
    require(rx==ry==0,'inconsistent core congruences')
    if horizontal is not None:
        floor2=(2//d)*(n2*w*h+g2*a*w+k2*b*h)
        lam2,rem=divmod(2*horizontal-floor2,a*b)
        if rem or (lam2-(S if d==2 else 0))%2:return False,None
        if min(lam2,lam2+g2,lam2+k2)<0:return False,None
        if d==2 and mixed is not None and lam2<abs(u-v):return False,None
    if d==2 and S%2:return no,None
    r=2//d
    n=S//d+r
    if mixed is None:u,v=(S,0) if d==1 else (S//2,S//2)
    if d==2 and u!=v:return no,None
    g,i=divmod(X-n*w,b)
    k,j=divmod(Y-n*h,a)
    if i or j or min(g,k)<0:return no,None
    require((p>0 or g==0) and (q>0 or k==0),'impossible negative core count')
    base=r*(n*w*h+g*a*w+k*b*h)
    if horizontal is None:lam=0
    else:
        lam,z=divmod(horizontal-base,a*b)
        if z or lam<0 or lam>g*k:return no,None
    return True,Layout(W,H,a,b,sigma,d,n,w,h,g,k,lam,u,v)


def main():
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('W','H','a','b'):
        parser.add_argument(name,type=int)
    parser.add_argument('--signs',nargs=2,type=int,choices=(-1,1))
    parser.add_argument('--mixed',nargs=4,type=int,metavar=('T00','T01','T10','T11'))
    parser.add_argument('--horizontal',type=int,help='required number of width-b tiles')
    parser.add_argument('--index',type=int,help='zero-based rank at the area bound')
    ns=parser.parse_args()
    T=None if ns.mixed is None else [ns.mixed[:2],ns.mixed[2:]]
    try:
        ok,C=solve(ns.W,ns.H,ns.a,ns.b,T,ns.horizontal,ns.signs)
    except ValueError as exc:
        parser.error(str(exc))
    print({True:'attained', False:'impossible', None:'inconclusive'}[ok])
    if ok:
        print('tiles',C.count,'of width b',C.horizontal)
        print('mixed',C.u,C.v,C.v,C.u)
    if ns.index is not None:
        if not ok or not 0<=ns.index<C.count:
            parser.error('an index requires an attainable request and an in-range rank')
        print('tile',*C.tile(ns.index))

if __name__=='__main__':
    main()
