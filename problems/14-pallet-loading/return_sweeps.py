"""Indexed packings accompanying 'Return levels and cyclic arrays in pallet loading'.

Reduced positive integer data only. With two strict minima the area decision
is ordinary. At a tie all answers refer only to the products named by --signs.
The public solve and tile interfaces use the supplied order of the two axes.
The reader and its decisions require no imported project modules.
"""
from dataclasses import dataclass
from math import gcd


def require(test, reason):
    if not test:
        raise ValueError(reason)


def ceildiv(n,d):
    return -(-n//d)


def floors(n,m,c,d):
    """Sum of floor((c*i+d)/m) over i in [0,n)."""
    ans=0
    while True:
        q,c=divmod(c,m)
        r,d=divmod(d,m)
        ans+=n*(n-1)//2*q+n*r
        n,d=divmod(c*n+d,m)
        if not n:
            return ans
        m,c=c,m


def levels(E,b,w,f,L):
    """All E required residues must fit on the cut interval [0,L]."""
    if L<0:
        return False
    if L>=w-1:
        return True
    c,d=(-b,-b) if f==1 else (b,0)
    return floors(E,w,c,d+w-1-L)==floors(E,w,c,d)


@dataclass(frozen=True)
class Board:
    W:int
    H:int
    a:int
    b:int
    S:int
    d:int
    z:int
    sigma:int
    tau:int
    nu:int
    w:int
    h:int
    X:int
    Y:int
    g:int
    k:int

    @classmethod
    def make(cls,W,H,a,b,signs=None,span=2,repeat=1):
        require(all(type(x)==int and x>0 for x in (W,H,a,b))
                and min(a,b)>2 and gcd(a,b)==1,'positive reduced integer sides required')
        N,A=divmod(W*H,a*b)
        d,z=span,repeat
        require(type(d)==type(z)==int and d>=2 and z>=1 and d*z<min(a,b),
                'integer span and repetition outside supported range')
        S=A//(d*z)
        require(N and S and d*z*S==A and d+z*S<=a and z*d+S<=b,
                'repeated-step area promise required')
        def matches(s,t):
            return (W-d*s)%a==(H-s*z*S)%a==(W+t*S)%b==(H+z*d*t)%b==0
        if signs is None:
            require(z*S+d<a and S+z*d<b,'select signs at a tie')
            pairs=[(s,t) for s in (-1,1) for t in (-1,1) if matches(s,t)]
            require(len(pairs)==1,'inputs lack the promised residue products')
            s,t=pairs[0]
        else:
            require(isinstance(signs,(list,tuple)) and len(signs)==2
                    and all(type(z)==int and z in (-1,1) for z in signs)
                    and matches(*signs),'invalid signs or residues')
            s,t=signs
        U=pow(b,-1,a)
        nu=1 if 2*U<a else -1
        h=nu*U%a
        w=(b*h-nu)//a
        X=(W-d*s)//a
        Y=(H+d*z*t)//b
        m=S+d*s*t
        g,i=divmod(t*nu*X-m*w,b)
        k,j=divmod(s*nu*Y-z*m*h,a)
        require(i==j==0 and 0<d*z*w<b and 0<d*z*h<a,'inconsistent displacements')
        return cls(W,H,a,b,S,d,z,s,t,nu,w,h,X,Y,g,k)

    @property
    def tied(self):return self.d+self.z*self.S==self.a or self.S+self.z*self.d==self.b
    @property
    def e(self):return self.nu*self.sigma
    @property
    def f(self):return self.nu*self.tau
    @property
    def return_width(self):return self.b-self.d*self.w
    @property
    def band_rows(self):return self.b-self.d*self.z*self.w
    @property
    def s(self):return self.a-self.d*self.z*self.h
    @property
    def count(self):return self.W*self.H//(self.a*self.b)
    @property
    def base(self):
        return self.d*(self.z*(self.S+self.d*self.e*self.f)*self.w*self.h
                       +self.g*self.z*self.a*self.w+self.k*self.b*self.h)
    @property
    def floor(self):
        return self.base+max(0,-self.g,-self.k)*self.a*self.b

    def transpose(self):
        require(self.z==1,'the larger span must be vertical')
        return Board.make(self.H,self.W,self.b,self.a,(-self.tau,-self.sigma),self.d)

    def fit(self):
        return all(z>=self.b*(z*pow(self.b,-1,self.a)%self.a)
                   for z in [self.W,self.H])


def grid(x,y,u,v,nx,rank):
    row,col=divmod(rank,nx)
    return x+u*col,y+v*row,u,v


def square_pattern(n,u,i,j):
    """A square with diagonal table entry u and margin n-2."""
    if u and u<n-2:
        p=u+1
        if i<p<=j:return 2,0,False
        if j<p<=i:return 0,2,False
        if j<p:n,flip=p,True
        else:n,i,j,flip=n-p,i-p,j-p,False
    else:flip=(u==n-2)
    mirror=lambda c:n-1-c if flip else c
    cols=(mirror(i),mirror((i+1)%n))
    m=mirror(j)
    rows=(m,(m-1)%n)
    return sum(c<j for c in cols),sum(r<i for r in rows),j in cols


def cyclic(n,d,i,j):
    def prefix(x):
        q,r=divmod(x,n)
        return q*d+min(d,r)
    return prefix(j-i)-prefix(-i),prefix(j+1)-prefix(j-i+1),(j-i)%n<d


def pattern(n,d,u,i,j):
    return cyclic(n,d,i,j) if u is None else square_pattern(n,u,i,j)


def avoiding(n,c,d,u,i,j):
    """Avoid an upper-right corner by an opposite join or a complement."""
    if n<2*d:
        q=n-d
        if i<d and j<d:F,G,M=cyclic(d,q,i,j)
        elif i<d:F,G,M=q,0,False
        elif j<d:F,G,M=0,q,False
        else:F,G,M=j-d,i-d,True
        return j-F,i-G,not M
    p=max(d,c)
    q=n-p
    u1=u2=None
    if u is not None:
        u1=min(u-1,p-2)
        u2=u-1-u1
    if i<p and j>=q:return pattern(p,d,u1,i,j-q)
    if i>=p and j<q:return pattern(q,d,u2,i-p,j)
    if i<p:return 0,0,False
    return d,d,False


def cell(B,x,y,i,j,rank,signature):
    F,G,mark=signature
    x+=B.a*B.w*j+B.nu*F
    y+=B.b*B.h*i-B.nu*G
    if mark:return grid(x,y,B.b,B.a,B.h,rank)
    return grid(x,y,B.a,B.b,B.w,rank)

def cut_square(B,x,y,n,c,J,rho,u,upper,rank):
    """Square minus a rho by s anchor corner. upper=True removes lower left."""
    w,h,a,b=B.w,B.h,B.a,B.b
    cells=(n-J)*n
    if rank<cells*w*h:
        q,l=divmod(rank,w*h)
        i,j=divmod(q,n)
        if upper:i+=J
    else:
        rank-=cells*w*h
        cells=J*(n-c)
        if rank<cells*w*h:
            q,l=divmod(rank,w*h)
            i,j=divmod(q,n-c)
            if upper:j+=c
            else:i+=n-J
        else:
            rank-=cells*w*h
            # The corner's c by J block contains only vertical tiles.
            dx=c*w-rho
            dy=J*h-B.s
            if rank<c*w*dy:
                if upper:return grid(x,y+b*B.s,a,b,c*w,rank)
                return grid(x+a*(n-c)*w+B.d*B.nu,y+b*(n-J)*h-B.d*B.nu,a,b,c*w,rank)
            rank-=c*w*dy
            if upper:return grid(x+a*rho,y,a,b,dx,rank)
            return grid(x+a*(n-c)*w+B.d*B.nu,y+b*(n*h-B.s)-B.d*B.nu,a,b,dx,rank)
    if upper:
        F,G,mark=avoiding(n,c,B.d,u,n-1-i,n-1-j)
        sig=B.d-F-mark,B.d-G-mark,mark
    else:sig=avoiding(n,c,B.d,u,i,j)
    return cell(B,x,y,i,j,l,sig)


@dataclass(frozen=True)
class Layout:
    board:Board
    transposed:bool
    u:int|None
    kind:str

    @property
    def count(self):return self.board.count
    @property
    def horizontal(self):return self.board.floor
    @property
    def v(self):return None if self.u is None else self.board.S-self.u

    def tile(self,rank):
        if type(rank)!=int or not 0<=rank<self.count:
            raise IndexError(rank)
        if self.kind=='sweep':loc=self._sweep(rank)
        else:loc=self._single(rank)
        x,y,w,h=loc
        return (y,x,h,w) if self.transposed else loc

    def _sweep(self,rank):
        B=self.board
        a,b,w,h,X,f,nu=B.a,B.b,B.w,B.h,B.X,B.f,B.nu
        d,z=B.d,B.z
        E=-B.g
        C=b+d*w
        L=X-C
        bottom=d*z if f==-1 else 0
        def cut(j):
            if j==0:return 0 if f==1 else X
            if j==E+1:return L if f==1 else -C
            if f==1:return -j*b%w
            return max(L-(j-1)*b,(E-j)*b%w)
        def orders(j):
            return (j*C+cut(j)-cut(0))//w
        band=B.s*X+(d+d*z)*nu
        def start(j):
            return orders(j)*z*h*X+j*band
        used=start(E)
        core=used+(orders(E+1)-orders(E))*z*h*X
        if rank>=core:
            rank-=core
            y=B.H-(B.k-E)*a*b
            front=d*b*h*(B.k-E)
            if rank<front:return grid(0,y,b,a,d*h,rank)
            return grid(d*b*h,y,a,b,X-d*w,rank-front)
        lo,hi=0,E+1
        while hi>lo+1:
            j=(lo+hi)//2
            if start(j)<=rank:lo=j
            else:hi=j
        j=lo
        rank-=start(j)
        y=orders(j)*z*h+j*B.s
        n=orders(j+1)-orders(j)
        if rank<n*z*h*X:
            left=cut(j)
            dy=n*z*h
            front=n*n*z*w*h
            if rank<front:
                q,local=divmod(rank,w*h)
                i,t=divmod(q,n)
                if self.u is None:
                    F,G,M=cyclic(n,d,i//z,t)
                    sig=F,z*G+(i%z)*M,M
                else:
                    margin=orders(j)-2*(j-int(f==-1 and j>0))
                    u=max(0,min(n-2,self.u-margin))
                    sig=square_pattern(n,u,i,t)
                return cell(B,a*left,b*y+bottom*nu,i,t,local,sig)
            rank-=front
        else:
            rank-=n*z*h*X
            left=cut(j+1)
            y+=n*z*h
            dy=B.s
            front=(a+d*h)*B.band_rows
            if rank<front:
                return grid(a*left,b*y+nu*(bottom-d*z),b,a,a+d*h,rank)
            rank-=front
        if rank<left*dy:
            return grid(0,b*y+nu*(bottom-d*z),a,b,left,rank)
        rank-=left*dy
        right=cut(j+1)+C
        return grid(a*right+d*nu,b*y+bottom*nu,a,b,X-right,rank)

    def _single(self,rank):
        B=self.board
        a,b,w,h,nu=B.a,B.b,B.w,B.h,B.nu
        cap=B.k+1
        d=B.d
        I=ceildiv(B.return_width,w)
        J=ceildiv(B.s,h)
        c=I+d*cap
        rho=B.return_width+d*cap*w
        n=max(c+J,c+d,J+d)
        m=B.S+d*cap-n
        x=n*w
        t=n*h
        l=x-rho
        v=t-B.s
        y=t-(1-cap)*B.s
        u=v2=None
        if self.u is not None:
            credits=self.u-(2-cap)
            u=min(max(1,n-3),credits-(1-cap))
            v2=credits-u
        count=n*n*w*h-rho*B.s
        if rank<count:
            return cut_square(B,0,0,n,c,J,rho,u,False,rank)
        rank-=count
        count=m*m*w*h-(1-cap)*rho*B.s
        if rank<count:
            if not cap:
                return cut_square(B,a*l,b*y,m,I,J,rho,v2,True,rank)
            q,r=divmod(rank,w*h)
            i,j=divmod(q,m)
            return cell(B,a*l,b*y,i,j,r,pattern(m,d,v2,i,j))
        rank-=count
        count=(B.s+d*cap*h)*B.band_rows
        if rank<count:
            return grid(a*l+d*nu,b*v-d*nu,b,a,B.s+d*cap*h,rank)
        rank-=count
        count=(B.X-x)*y
        if rank<count:
            return grid(a*x+d*nu,0,a,b,B.X-x,rank)
        return grid(0,b*t-d*nu,a,b,l,rank-count)

def solve(W,H,a,b,mixed=None,horizontal=None,signs=None,*,span=2,repeat=1):
    """Return True and a layout, False and None, or None and None.

    With two strict minima the sweep theorem decides ordinary attainment.
    At a tie, False excludes only the products selected by the supplied
    signs. Both the orientation and table tests retain this restriction.
    Prescribed mixed tables require two classes on each axis. A negative
    result at the candidate orientation minimum alone need not decide
    attainment without that count.
    """
    return _decide(Board.make(W,H,a,b,signs,span,repeat),mixed,horizontal)


def _decide(B,mixed,horizontal):
    a,b,span,repeat=B.a,B.b,B.d,B.z
    u=None
    if mixed is not None:
        require(span==2 and repeat==1,'prescribed tables require two classes on each axis')
        require(isinstance(mixed,(list,tuple)) and len(mixed)==2 and
                all(isinstance(r,(list,tuple)) and len(r)==2 for r in mixed)
                and all(type(v)==int for r in mixed for v in r),'integer 2 by 2 table required')
        (u,v),(j,i)=mixed
        if min(u,v)<0 or u!=i or v!=j or u+v!=B.S:return False,None
    if horizontal is not None:
        require(type(horizontal)==int,'integer count required')
        if horizontal<max(0,B.floor) or horizontal>B.count or (horizontal-B.base)%(a*b):
            return False,None
    if not B.fit():return False,None
    variants=[B,B.transpose()] if repeat==1 else [B]
    for Q in variants:
        available=Q.X-(Q.b+span*Q.w if Q.e==1 else Q.return_width)
        if Q.g<0 and not levels(-Q.g,Q.b,Q.w,Q.f,available):
            return False,None
    if horizontal is not None and horizontal!=B.floor:return None,None
    for idx,Q in enumerate(variants):
        tr=bool(idx)
        E=-Q.g
        if Q.e==1 and E>0 and Q.k>=E:
            index=(u if u is not None else 0) if span==2 and repeat==1 else None
            return True,Layout(Q,tr,index,'sweep')
        if repeat==1 and Q.e==Q.f==1 and E==1 and Q.k in (-1,0):
            cap=Q.k+1
            I,J=ceildiv(Q.return_width,Q.w),ceildiv(Q.s,Q.h)
            c=I+span*cap
            n=max(c+J,c+span,J+span)
            m=Q.S+span*cap-n
            if m<(c if cap else n):
                return (False if horizontal is not None else None),None
            if span!=2:return True,Layout(Q,tr,None,'one return')
            low=4-2*cap
            high=max(1,n-3)+(m-2 if cap else max(1,m-3))+2-cap
            if u is not None and not low<=u<=high:return None,None
            return True,Layout(Q,tr,u if u is not None else low,'one return')
    return None,None


def main():
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('W','H','a','b'):
        parser.add_argument(name,type=int)
    parser.add_argument('--signs',nargs=2,type=int,choices=(-1,1),
                        help='required at a tie to select the two products')
    parser.add_argument('--mixed',nargs=4,type=int,metavar=('T00','T01','T10','T11'))
    parser.add_argument('--span',type=int,default=2)
    parser.add_argument('--repeat',type=int,default=1)
    parser.add_argument('--horizontal',type=int)
    parser.add_argument('--index',type=int)
    ns=parser.parse_args()
    mat=(ns.mixed[:2],ns.mixed[2:]) if ns.mixed is not None else None
    try:
        board=Board.make(ns.W,ns.H,ns.a,ns.b,ns.signs,ns.span,ns.repeat)
        ok,L=_decide(board,mat,ns.horizontal)
    except ValueError as exc:
        parser.error(str(exc))
    rejected='impossible for selected products' if board.tied else 'impossible'
    print({True:'attained',False:rejected,None:'inconclusive'}[ok])
    if ok:
        print(L.kind,'tiles',L.count,'of width b',L.horizontal)
        if L.u is not None:print('mixed',L.u,L.v,L.v,L.u)
    if ns.index is not None:
        if not ok or not 0<=ns.index<L.count:
            parser.error('an index requires an attained request and an in-range rank')
        print('tile',*L.tile(ns.index))


if __name__=='__main__':
    main()
