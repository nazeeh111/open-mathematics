"""A direct-address crossing table for unequal horizontal band heights."""
from dataclasses import dataclass
from math import gcd

from cyclic import Grid, normalized


def _bound(x,m):
    return max(0,min(x,m))


@dataclass(frozen=True)
class Unequal:
    U: int
    D: int
    sign: int
    strips: int = 0
    transpose: bool = False


class Schedule:
    """All quantities refer to normalized positions, in directed axis order."""
    def __init__(self,W,H,a,b,z):
        if (type(z) is not Unequal or type(z.transpose) is not bool
                or any(type(k) is not int for k in (z.U,z.D,z.sign,z.strips,W,H,a,b))
                or z.sign not in (-1,1) or min(W,H,z.U,z.D)<=0 or z.strips<0
                or not 2<=a<b or gcd(a,b)!=1):
            raise ValueError("invalid table parameters")
        if z.transpose:
            W,H=H,W
        p=a*b
        H-=p*z.strips
        self.W,self.H,self.a,self.b,self.z=W,H,a,b,z
        U,D,s=z.U,z.D,z.sign
        beta,r=divmod(H-U,b)
        if U%a or r or beta<=0 or (W-s*D)%b:
            raise ValueError("height sum or width residue")
        if s==1:
            m,L=U//b,(b+a-1)//a*a
        else:
            m,L=(U+b-1)//b,b//a*a
        if m<=0 or s*(U-m*L)<0:
            raise ValueError("cannot split the height")
        self.beta,self.m,self.L=beta,m,L
        self.eps=(beta*W+s*m*D)%a
        self.loss=abs(U-m*b)*D+b*self.eps
        self.first=(s*(self.eps-W))%a
        self.rest=(-s*W)%a
        surplus=m*D-self.first-(beta-1)*self.rest
        if surplus<0 or surplus%a:
            raise ValueError("insufficient total shift")
        self.share,self.extra=divmod(surplus//a,beta)
        # Entries after the first have just two possible values, in order.
        choices=[self.quota(1),self.quota(beta)]
        if beta>1:
            choices.append(self.quota(2))
        self.stride=min(D,min(choices))
        self.ranks=m+beta-1
        self.fast=False
        if self.stride>0:
            ranks=(D+max(choices)+self.stride-1)//self.stride
            if ranks<self.ranks:
                self.ranks,self.fast=ranks,True
        self.required=self.ranks*(p+D)+a
        if W<self.required:
            raise ValueError("not enough width to guarantee all runs")

    def total(self,j):
        """Sum of the first j assigned shifts."""
        return ((self.first if j else 0)+max(0,j-1)*self.rest
                +self.a*(j*self.share+min(j,self.extra)))

    def quota(self,j):
        return self.total(j)-self.total(j-1)

    def meet(self,i,j):
        """Endpoints of A and B incident to one crossing."""
        if not (1<=i<=self.m and 1<=j<=self.beta):
            raise IndexError("bad crossing index")
        s,D=self.z.sign,self.z.D
        u=self.quota(j)
        z=(i-self.m)*D+self.total(j)
        if self.fast:
            if z<=0:
                return 0,0
            if z>=D+u:
                return self.W,self.W
            rank=(z-1)//self.stride
        else:
            rank=i+j-2
        overlap=max(0,min(D,z)-max(0,z-u))
        p=self.a*self.b
        start=rank*(p+D)+(D if s<0 else 0)
        # Solve x = eta * row prefix (mod b),
        #       x + eta * overlap = -eta * column prefix (mod a).
        left=s*_bound(z-u,D)
        right=-s*(_bound(z-D,u)+overlap)
        value=left+self.b*((right-left)*pow(self.b,-1,self.a)%self.a)
        x=start+(value-start)%p
        return x,x+s*overlap

    def _grid(self,x,y,w,h,cols,rows):
        if not cols or not rows:
            return None
        if self.z.transpose:
            return Grid(y,x,h,w,rows,cols)
        return Grid(x,y,w,h,cols,rows)

    def segment(self,kind,i,j):
        """All internal runs, including the two endpoint runs of each band."""
        a,b=self.a,self.b
        if kind=="A" and 1<=i<=self.m and 0<=j<=self.beta:
            x=0 if j==0 else self.meet(i,j)[1]
            end=self.W if j==self.beta else self.meet(i,j+1)[0]
            h=self.L if i>1 else self.z.U-(self.m-1)*self.L
            y=(self.m-i)*self.L+j*b
            w,t,rows=b,a,h//a
        elif kind=="B" and 0<=i<=self.m and 1<=j<=self.beta:
            x=0 if i==0 else self.meet(i,j)[0]
            end=self.W if i==self.m else self.meet(i+1,j)[1]
            if j==1 and end==self.W and x<end:
                end-=self.eps
            y=(self.z.U if i==0 else (self.m-i)*self.L)+(j-1)*b
            w,t,rows=a,b,1
        else:
            raise IndexError("bad run index")
        if not 0<=x<=end<=self.W or (end-x)%w or rows<1:
            raise ArithmeticError("invalid band geometry")
        return self._grid(x,y,w,t,(end-x)//w,rows)

    def full_strips(self):
        """At most two grids for all of the omitted height periods."""
        a,b=self.a,self.b
        k=self.z.strips
        cols=(self.W*pow(a,-1,b))%b
        return tuple(g for g in (
            self._grid(0,self.H,a,b,cols,k*a),
            self._grid(a*cols,self.H,b,a,(self.W-a*cols)//b,k*b)) if g)


def verify_unequal(A,B,a,b,n,z,board=None):
    W,H,a,b,_=normalized(A,B,a,b,n)
    if board is not None:
        if (type(board) not in (tuple,list) or len(board)!=2
                or any(type(i) is not int or i<=0 for i in board)
                or board[0]>W or board[1]>H):
            return False
        W,H=board
    try:
        table=Schedule(W,H,min(a,b),max(a,b),z)
    except ValueError:
        return False
    return W*H-table.loss>=n*a*b


def unequal(A,B,a,b,n):
    """Search a constant number of choices, including the 30p by 3p theorem."""
    W,H,a,b,_=normalized(A,B,a,b,n)
    a,b=sorted((a,b))
    p=a*b
    if a<2 or min(W,H)<b or max(W,H)<p:
        return None
    for flip in (False,True):
        w,h=(H,W) if flip else (W,H)
        u=a*(h*pow(a,-1,b)%b)
        for k in sorted({0,max(0,h//p-3)}):
            B0=h-k*p
            for U in (u,u+p,u+2*p):
                if not 0<U<B0:
                    continue
                for sign in (1,-1):
                    for D in (sign*w%b,sign*w%b+b):
                        z=Unequal(U,D,sign,k,flip)
                        if verify_unequal(W,H,a,b,n,z):
                            return z
    return None
