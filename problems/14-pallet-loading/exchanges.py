"""Two linear column bounds and an indexed schedule of group exchanges.

Coordinates are integral after gcd normalization. A successful plan describes
the optimum on its stated board. Only the tests traverse all the grid runs.
"""
from dataclasses import dataclass, fields
from math import gcd

from cyclic import Grid, normalized


def _portion(x, start, total):
    """Intersection length of [0,x) and [start,start+total)."""
    return min(max(x-start, 0), total)


@dataclass(frozen=True)
class _Move:
    lo: int                  # number of rows in the settled prefix
    rows: int                # selected rows
    shift: int
    prefix_phase: int
    initial: int             # initial phase of the selection
    plus: int                # total supplies before this move
    minus: int


@dataclass(frozen=True)
class _Allocation:
    a: int
    s: int
    beta: int
    C: int
    P: int
    Q: int

    def _raw(self, j):
        if not j:
            return 0, 0
        a,s,C = self.a,self.s,self.C
        if C <= 0:
            return 0, j*s-a*C
        if C < self.beta:
            return min(j,C)*(a-s), max(0,j-C)*s
        return j*(a-s)+a*(C-self.beta), 0

    def prefix(self, j):
        """Positive and negative amounts sent to bands numbered below j."""
        if not j:
            return 0, 0
        take = self.beta*self.s+self.P-self.Q-self.a*self.C
        debt = self._raw(self.beta)[1]
        both = self.Q-max(0,debt-take)
        p,q = self._raw(j)
        return p+max(0,take-debt)+both, max(0,q-take)+both

    def transferred(self, j, plus, minus):
        """Cumulative signed amount on band j, given two supply prefixes."""
        p,q = self.prefix(j)
        x,y = self.prefix(j+1)
        return _portion(plus,p,x-p)-_portion(minus,q,y-q)


class _Indexed:
    """Fixed-width schedule shared by the strip constructions."""

    def grid_at(self, i, part, run):
        """One grid, or None for an empty part. Indexing starts at zero.

        In each move i the prefix has part 0 and run 0. The active group
        and suffix have parts 1 and 2 with runs 0..2*beta. Vertical band j
        has part 3+j with runs 0..4. Coordinates use the original axis order.
        """
        beta,a,b = self.beta,self.a,self.b
        if (not all(type(x) is int for x in (i,part,run))
                or not 0<=i<self.moves or not 0<=part<3+beta
                or not 0<=run<=(0 if not part else 2*beta if part<3 else 4)):
            raise IndexError((i,part,run))
        p = a*b
        z = self._move(i)
        alloc = self._allocation()
        start = i*self.frame
        last = i+1==self.moves

        def finish(w, phase):
            if last:
                return self.W-(self.W-phase)%w
            return start+self.frame+phase%w

        def band(j):
            P,Q = z.plus,z.minus
            x = alloc.transferred(j,P,Q)
            y = alloc.transferred(j,P+max(z.shift,0),Q+max(-z.shift,0))
            return -x,-y

        def ends(stage, j):
            # Return old and new edges in horizontal, vertical order.
            u,v = band(j)
            if stage==1:
                pos,neg = alloc.prefix(j)
                passed = (_portion(pos,z.plus,max(0,z.shift))-
                          _portion(neg,z.minus,max(0,-z.shift)))
                phase = z.initial+passed
                shift = u-v
            else:
                phase = z.initial+z.shift if stage==2 else 0
                shift = 0
            ordinal = stage*beta+(j if stage<2 else beta-1-j)
            lo = start+2*p*(ordinal+1)
            dh,dv = max(0,-shift),max(0,shift)
            xa = (u if stage<2 else v)-dv
            xb = phase-dh
            x = lo+(xa-lo+(xb-xa)*pow(a,-1,b)*a)%p
            return x+dh,x+dv,x+dv,x+dh

        base,top = z.lo*a,(z.lo+z.rows)*a
        if part==0:
            left,right = start+z.prefix_phase,finish(b,z.prefix_phase)
            y,w,h,rows = 0,b,a,z.lo
        elif part<3:
            active = part==1
            rows = z.rows if active else self.alpha-z.lo-z.rows
            if not rows:
                return None

            def step(t):
                up = 1 if active else 0
                if t<beta:
                    return ends(up,t)
                return ends(3-up,2*beta-t-1)

            y = (base if active else top)+min(run,2*beta-run)*b
            left = step(run-1)[2] if run else start+(z.initial if active else 0)
            right = (step(run)[0] if run<2*beta else
                     finish(b,z.initial+z.shift if active else 0))
            w,h = b,a
        else:
            j = part-3
            before,after = band(j)
            full = self.alpha*a
            y = (full,top,base,top,full)[run]+j*b
            left = ends(run-1,j)[3] if run else start+before%a
            right = ends(run,j)[1] if run<4 else finish(a,after)
            w,h,rows = a,b,1
        if not rows or left==right:
            return None
        if left>right or (right-left)%w:
            raise ArithmeticError("phase or length mismatch")
        cols = (right-left)//w
        if self.transpose:
            return Grid(y,left,h,w,rows,cols)
        return Grid(left,y,w,h,cols,rows)


@dataclass(frozen=True)
class Exchanges(_Indexed):
    W: int
    H: int
    a: int
    b: int
    alpha: int
    beta: int
    recipe: str
    T: int                   # number of groups for the one-band case
    C: int                   # vertical correction actually requested
    transpose: bool = False

    @property
    def D(self):
        return self.b//self.a

    @property
    def r(self):
        return self.W%self.b

    @property
    def v(self):
        return min(self.alpha-self.D, self.beta*self.a)

    @property
    def short(self):
        return max(0,min(self.T,(self.D+1)*self.T-self.alpha))

    @property
    def count(self):
        extra = {"single":min(self.D*self.short,self.alpha),
                 "high":0, "low":self.alpha, "short":self.D,
                 "repeat":self.alpha+self.D}[self.recipe]
        return self.W//self.b*self.alpha+self.W//self.a*self.beta+extra+self.C

    @property
    def frame(self):
        return (8*self.beta+4)*self.a*self.b

    @property
    def error(self):
        z = self.r if self.recipe=="high" else -2*(self.b-self.r)
        return (self.beta*(self.W%self.a)+z)%self.a

    @property
    def moves(self):
        return {"single":self.T, "high":4*self.v,
                "low":2*self.v+3, "short":1, "repeat":3}[self.recipe]

    def _allocation(self):
        b,r = self.b,self.r
        c = b-r
        if self.recipe=="single":
            P,Q = (self.T-self.short)*r,self.short*c
        elif self.recipe=="short":
            P,Q = 0,c
        elif self.recipe=="repeat":
            P,Q = 0,b+2*c
        else:
            v,e = self.v,self.error
            P,Q = v*e,(v+1)*e
            if self.recipe=="high":
                P,Q = P+v*r,Q+(v-1)*r
            else:
                Q += 2*c
        return _Allocation(self.a,self.W%self.a,self.beta,self.C,P,Q)

    def _move(self, i):
        D,b,r = self.D,self.b,self.r
        c,v = b-r,self.v
        if self.recipe=="single":
            L = self.T-self.short
            if i<L:
                return _Move(i*(D+1),D+1,r,r,0,i*r,0)
            start = L*(D+1)+(i-L)*D
            return _Move(start,min(self.alpha-start,D),-c,r,0,L*r,(i-L)*c)
        if self.recipe=="short":
            return _Move(0,D,-c,0,0,0,0)
        if self.recipe=="repeat":
            if not i:
                return _Move(0,D,-b,0,0,0,0)
            P,Q = 0,b
            i -= 1
        else:
            e = self.error

            def advance(k, d, p, q):
                row,back = divmod(k,2)
                return _Move(row+back,D+1-back,-d if back else d,d,
                             d if back else 0,p+(row+back)*d,q+row*d)

            if i<2*v-1:
                return advance(i,e,0,0)
            # Return the last v rows first, then the first D.
            if i==2*v-1:
                return _Move(D,v,-e,e,e,v*e,(v-1)*e)
            if i==2*v:
                return _Move(0,D,-e,0,e,v*e,v*e)
            P,Q = v*e,(v+1)*e
            i -= 2*v+1
            if self.recipe=="high":
                return advance(i,r,P,Q)
        return _Move(i*D,D if not i else self.alpha-D,-c,r,0,P,Q+i*c)


def strip_plan(W,H,a,b,transpose=False):
    """Find an optimum on this normalized, directed strip, or return None."""
    a,b = sorted((a,b))
    if a<2 or a>=b or gcd(a,b)!=1:
        return None
    beta = (H*pow(b,-1,a))%a
    alpha = (H-beta*b)//a
    D,lam = divmod(b,a)
    g = alpha*a//b
    if not (beta and g>=1 and g*(a-lam)<a and beta*lam<a):
        return None
    r,s = W%b,W%a
    c = b-r
    frame = (8*beta+4)*a*b

    def plan(mode, C, T=0):
        return Exchanges(W,H,a,b,alpha,beta,mode,T,C,transpose)

    if beta==1:
        N = (alpha+D-1)//D
        if W<(N+1)*frame:
            return None

        def score(T):
            return min(r*T,a*alpha-c*T,r*T-lam*((D+1)*T-alpha))

        T = max((alpha//(D+1),(alpha+D)//(D+1),alpha//D,N),key=score)
        M = max(0,min(T,(D+1)*T-alpha))
        return plan("single",(s+r*(T-M)-c*M)//a,T)

    k = alpha-D
    if b<2*beta*a or W<(4*min(k,beta*a)+5)*frame:
        return None
    ch,eh = divmod(beta*s+r,a)
    cl,el = divmod(beta*s-2*c,a)
    if ch>=alpha+cl and (a-s)*ch<=k*(r+eh):
        return plan("high",ch)
    if ch<=alpha+cl and (a-s)*cl<=k*el:
        return plan("low",cl)
    # The alternate move loses lambda*b before rounding the tile count.
    if ch>alpha+cl:
        return plan("short",(beta*s-c)//a)
    return plan("repeat",(beta*s-2*c-b)//a)


def exchanges(A,B,a,b,n):
    """Return the canonical optimum schedule, False for NO or None off domain."""
    W,H,a,b,_ = normalized(A,B,a,b,n)
    for flip in (False,True):
        p = strip_plan(W,H,a,b,flip)
        if p is not None:
            return p if p.count>=n else False
        W,H = H,W


def verify_exchanges(A,B,a,b,n,plan):
    """Recompute the entire rule and its count. Never call grid_at here."""
    W,H,a,b,_ = normalized(A,B,a,b,n)
    if type(plan) is not Exchanges:
        return False
    for f in fields(plan):
        if type(getattr(plan,f.name)) is not f.type:
            return False
    if plan.transpose:
        W,H = H,W
    if not (0<plan.W<=W and 0<plan.H<=H):
        return False
    return (strip_plan(plan.W,plan.H,a,b,plan.transpose)==plan and
            plan.count>=n)
