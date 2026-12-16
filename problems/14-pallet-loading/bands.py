"""One full-line representation, forced residue products and width savings.

The verifier evaluates two compressed constructions on the original five
integers. It never enumerates a long run. Rectangles in the internal
schedule are homogeneous grids, with exclusive right and top coordinates.
"""
from dataclasses import dataclass
from math import gcd

from cyclic import Grid, bar_bound, normalized, representations


@dataclass(frozen=True)
class Bands:
    """a is the side with the negative sign. The short name C is C_0."""
    a: int
    b: int
    R: int
    T: int
    d: int
    M: int
    C: int
    transpose: bool = False

    @property
    def height(self):
        return self.R*self.M + self.T*self.C

    @property
    def waste(self):
        return self.R*self.T*self.d*(self.M-self.C)

    @property
    def N(self):
        return self.a * (self.d*pow(self.a,-1,self.b) % self.b)

    @property
    def base(self):
        return (self.R+self.T)*self.N - self.R*self.d

    @property
    def ceiling(self):
        """Necessary upper bound on saved periods for the stated promise."""
        p, n, r, t = self.a*self.b, self.N, self.R, self.T
        return min((r+t)*(t*n//p)//t, (r+t)*(r*(n-self.d)//p)//r)

    @property
    def savings(self):
        """Width saving in full periods of the Euclidean construction."""
        r,t,n,p = self.R,self.T,self.N,self.a*self.b
        result = 0
        while min(r,t):
            if r>t:
                r,t = t,r
            mult,t = divmod(t,r)
            result += mult*(r*n//p)
        return result

    def valid(self):
        values = self.a,self.b,self.R,self.T,self.d,self.M,self.C
        return (all(type(i) is int and i>0 for i in values)
                and type(self.transpose) is bool and gcd(self.a,self.b)==1
                and gcd(self.R,self.T)==1
                and self.M>self.C and self.M%self.a==self.C%self.b==0
                and self.R*self.d < self.a and self.T*self.d < self.b)

    def method(self, W):
        """Select a construction for this exact width, if implemented."""
        if not self.valid() or type(W) is not int or W<=0:
            return None
        k, rem = divmod(self.base-W,self.a*self.b)
        if rem:
            return None
        if k <= self.savings:
            return "euclidean"
        if min(self.R,self.T)==2 and k <= self.ceiling:
            return "staggered"
        return None

    def families(self, W):
        """Return a logarithmic number of affine grid families."""
        mode = self.method(W)
        if not mode:
            raise ValueError("width outside the implemented constructions")
        if mode=="euclidean":
            return tuple(_euclidean(self,W))
        return tuple(_staggered(self,W))

    def grid_at(self, W, index):
        for f in self.families(W):
            if index < f.count:
                return f.get(index,self.transpose)
            index -= f.count
        raise IndexError("grid index outside the schedule")


@dataclass(frozen=True)
class Family:
    count: int
    tile: tuple[int,int]
    edges: tuple[int,int,int,int]
    step: tuple[int,int,int,int] = (0,0,0,0)

    def get(self,i,transpose=False):
        if not 0 <= i < self.count:
            raise IndexError("index outside the family")
        x,y,end,top = (k+i*l for k,l in zip(self.edges,self.step))
        w,h = self.tile
        if min(end-x,top-y)<=0 or (end-x)%w or (top-y)%h:
            raise ArithmeticError("grid dimensions do not fit the tiles")
        g = Grid(x,y,w,h,(end-x)//w,(top-y)//h)
        if transpose:
            return Grid(y,x,h,w,g.rows,g.columns)
        return g


def _euclidean(z,W):
    A,B = (z.b,z.a),(z.a,z.b)
    r,t = z.R,z.T
    M,C = z.M,z.C
    n,p = z.N,z.a*z.b
    L = Y = 0
    while t:
        m = min(r,t)
        N = m*n%p
        D = N-m*z.d
        # The whole of one side of the active stack leaves at every step.
        # The count is a Euclidean quotient, keeping the final tie for t.
        if r<=t:
            q = t//r
            top = Y+t*C+r*M
            shift = (N,0,N,-r*C)
            yield Family(q,B,(L,Y,L+N,Y+t*C),shift)
            yield Family(q,A,(L,Y+t*C,L+D,top),(N,-r*C,N,-r*C))
            yield Family(q,B,(L+D,top-r*C,W,top),(N,-r*C,0,-r*C))
            t -= q*r
            L += q*N
        else:
            q = (r-1)//t
            top = Y+t*C+r*M
            yield Family(q,B,(L,Y,L+N,Y+t*C),(D,t*M,D,t*M))
            yield Family(q,A,(L,Y+t*C,L+D,top),(D,t*M,D,0))
            yield Family(q,A,(L+N,Y,W,Y+t*M),(D,t*M,0,t*M))
            r -= q*t
            Y += q*t*M
            L += q*D
    yield Family(1,A,(L,Y,W,Y+r*M))


def _staggered(z,W):
    # Two long routes P each cross m fresh Q bands and the same middle Q.
    # U is the stride of P, V is its run length for a single small exchange.
    m = max(z.R,z.T)//2
    P,Q = (z.b,z.a),(z.a,z.b)
    h,g = z.M,z.C
    U,V = z.N,z.N-z.d
    if z.T==2:
        P,Q,h,g,U,V = Q,P,g,h,V,U
    p = z.a*z.b
    U2,V2 = 2*U-p,2*V-p
    # A row of m consecutive exchanges with fresh Q bands.
    def run(L,Y):
        yield Family(m,P,(L,Y,L+V2,Y+h),(U2,g,U2,g))
        yield Family(m,Q,(0,Y+h,L+U2,Y+h+g),(0,g,U2,g))
        yield Family(m,Q,(L+V2,Y,W,Y+g),(U2,g,0,g))
    yield from run(0,0)
    y = h+m*g
    yield Family(1,P,(0,y,V,y+h))
    yield Family(1,Q,(0,y+h,U,y+h+g))
    yield from run(U,y+g)
    # The middle Q travels from the second P to the first.
    x = m*U2+V2
    F = x+U-V
    yield Family(1,P,(m*U2,m*g,x,y))
    if F>V:
        yield Family(1,Q,(V,y,F,y+g))
    yield Family(1,Q,(x,m*g,W,(m+1)*g))
    yield Family(1,P,(F,(m+1)*g,W,y+g))
    yield Family(1,P,(U+m*U2,y+(m+1)*g,W,z.height))


def verify_bands(A,B,a,b,n,z,board=None):
    """The sufficiency checks need no uniqueness or small-waste assumption."""
    W,H,a,b,_ = normalized(A,B,a,b,n)
    if board is not None:
        if (type(board) not in (list,tuple) or len(board)!=2 or
                any(type(i) is not int or i<=0 for i in board)
                or board[0]>W or board[1]>H):
            return False
        W,H = board
    if type(z) is not Bands or not z.valid() or {a,b}!={z.a,z.b}:
        return False
    if z.transpose:
        W,H = H,W
    return z.height==H and z.method(W) is not None and W*H-z.waste>=n*a*b


def signed_cases(W,H,a,b,k,transpose=False):
    """All possible parameters when H alone has at most one filling sum."""
    p = a*b
    for a,b in ((a,b),(b,a)):
        r,s = -W%a,-H%a
        u,v = W%b,H%b
        if not r*s==u*v==k:
            continue
        d = gcd(r,u)
        R,T = r//d,u//d
        e = v//R
        M = a*(e*pow(a,-1,b)%b)
        z = Bands(a,b,R,T,d,M,M-e,transpose)
        if z.valid() and z.height==H and R*M<p and T*z.C<p:
            yield z


def one_dimension(A,B,a,b,n):
    """Return a Bands witness, False for proven NO, or None for unresolved.

    Require at most one representation on at least one axis and either
    0<k<min(a,b) or 0<k=D_a=D_b. Both tight products may have two signs.
    """
    W,H,a,b,_ = normalized(A,B,a,b,n)
    k = W*H-n*a*b
    flip = representations(H,a,b)>1
    if flip:
        W,H = H,W
    if (representations(H,a,b)>1 or
            not (0<k<min(a,b) or 0<k==bar_bound(W,H,a)==bar_bound(W,H,b))):
        raise ValueError("outside the one-dimension promise")
    undecided = False
    for z in signed_cases(W,H,a,b,k,flip):
        if z.method(W):
            return z
        if z.base-W <= z.ceiling*a*b:
            undecided = True
    return None if undecided else False
