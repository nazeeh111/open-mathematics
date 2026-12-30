"""Width thresholds from the order of long tiles in a stack.

Input integers are A,B,u,v,n as in TOPP 55. All plan coordinates use units
of gcd(u,v), in the original board order. A true result provides a witness.
A missing result is inconclusive. The common modular and degree threshold
is a necessary lower bound on the width.
"""
from dataclasses import dataclass
from math import gcd

from cyclic import Grid, footprint, normalized
from round_loss import Board, Plan, build, ceil_ratio


@dataclass(frozen=True, slots=True)
class Short:
    """Short-height packets are as wide or wider. Each run is one grid."""

    board: Board

    @property
    def d(self):
        P = self.board
        return ceil_ratio(P.f*P.t, P.f+P.s)

    def valid(self):
        P = self.board
        if type(P) is not Board or len(P)!=7 or any(type(x) is not int or x<=0 for x in P):
            return False
        return P.a<P.b and P.p*P.a<=P.q*P.b

    def width(self):
        P = self.board
        return P.t*P.p*P.a+self.d*(P.q*P.b-P.p*P.a)

    def grids(self, i):
        if not self.valid():
            raise ValueError("invalid short-packet layout")
        a,b,p,q,f,s,t = self.board
        if type(i) is not int or not 0<=i<t:
            raise IndexError("invalid lane")
        full,j = divmod(f*i,s+f)
        delta = q*b-p*a
        x = i*p*a+full*delta
        if j<=s:
            rows = (Grid(x+delta,0,a,b,p,j),
                    Grid(x,j*b,b,a,q,f),
                    Grid(x,j*b+f*a,a,b,p,s-j))
        else:
            tail = s+f-j
            rows = (Grid(x+delta,0,b,a,q,f-tail),
                    Grid(x+delta,(f-tail)*a,a,b,p,s),
                    Grid(x,(f-tail)*a+s*b,b,a,q,tail))
        return tuple(g for g in rows if g.rows)

    def tile(self, i):
        P = self.board
        if type(i) is not int or not 0<=i<P.N:
            raise IndexError("invalid tile")
        lane,index = divmod(i,P.f*P.q+P.s*P.p)
        for g in self.grids(lane):
            count = g.columns*g.rows
            if index<count:
                y,x = divmod(index,g.columns)
                return g.x+x*g.w, g.y+y*g.h, g.w, g.h
            index -= count
        raise ArithmeticError("invalid packet count")


@dataclass(frozen=True, slots=True)
class Witness:
    """A layout of at least the given count, read in lane order."""

    transpose: bool
    plan: Plan | Short

    @property
    def count(self):
        return self.plan.board.N-(self.plan.loss if type(self.plan) is Plan else 0)

    def tile(self, i):
        x,y,w,h = self.plan.tile(i)
        return Grid(y,x,h,w,1,1) if self.transpose else Grid(x,y,w,h,1,1)


def verify(A, B, u, v, n, witness):
    """Check a positive packing by the two constructive lemmas."""
    W,H,a,b,_ = normalized(A,B,u,v,n)
    if type(witness) is not Witness or type(getattr(witness,'transpose',None)) is not bool:
        return False
    z = getattr(witness,'plan',None)
    if type(z) not in (Short,Plan) or (type(z) is Plan and len(z)!=4):
        return False
    if type(getattr(z,'board',None)) is not Board or len(z.board)!=7 or not z.valid():
        return False
    if witness.transpose:
        W,H = H,W
    p = z.board
    return ((p.a,p.b)==tuple(sorted((a,b))) and z.width()<=W
            and p.H<=H and witness.count>=n)


def encode(A, B, u, v, n, witness):
    """Two flags, then ten fixed-width unsigned binary fields."""
    if not verify(A,B,u,v,n,witness):
        raise ValueError("the witness does not certify the request")
    width = max(A,B,u,v,n).bit_length()
    z = witness.plan
    extra = (0,0,0) if type(z) is Short else (z.d,z.loss,z.spare)
    fields = (*z.board,*extra)
    if any(k.bit_length()>width for k in fields):
        raise ValueError("field too large")
    flags = ("1" if witness.transpose else "0")+("1" if type(z) is Short else "0")
    return flags+"".join(format(k,f"0{width}b") for k in fields)


def read(A, B, u, v, n, bits):
    """Check the exact binary syntax and return a sound witness, else None."""
    normalized(A,B,u,v,n)
    width = max(A,B,u,v,n).bit_length()
    if type(bits) is not str or len(bits)!=2+10*width or set(bits)-{"0","1"}:
        return None
    fields = [int(bits[i:i+width],2) for i in range(2,len(bits),width)]
    board = Board(*fields[:7])
    if bits[1]=="1":
        if any(fields[7:]):
            return None
        plan = Short(board)
    else:
        plan = Plan(board,*fields[7:])
    witness = Witness(bits[0]=="1",plan)
    return witness if verify(A,B,u,v,n,witness) else None


@dataclass(frozen=True, slots=True)
class Decision:
    """The certificate may contain surplus tiles, discarded by rank."""

    fits: bool
    witness: Witness | None
    upper: int | None


def _heights(H, a, b):
    m,r = divmod(H,a)
    s = r//(b-a)
    f = m-s
    if f>s>=1 and (f-1)*(b-a)<a:
        return f,s
    return None


@dataclass(frozen=True, slots=True)
class Threshold:
    """All dimensions are in normalized units, before undoing transpose.

    At the indicated total, passing is the first width passing all degree
    tests. The geometric minimum lies between necessary and sufficient.
    When they agree, this is an exact width decision for the total.
    """

    board: Board
    transpose: bool
    base: int
    step: int
    next_row: int
    passing: int
    necessary: int
    sufficient: int

    def at(self, W, n):
        """Decide when the proved bounds already settle this request."""
        P = self.board
        bound = None
        if W<self.next_row:
            bound = P.N-int(W<self.necessary)
            if n>bound:
                return Decision(False,None,bound)
        if W<self.base+self.step:
            return None
        if P.delta<=0:
            plan = Short(P)
            if plan.width()>W:
                return None
        else:
            d,x = divmod(W-self.base,self.step)
            plan = build(P,d,x)
            if plan is None:
                return None
        w = Witness(self.transpose,plan)
        if n>w.count:
            return None
        return Decision(True,w,bound)


def _families(H, a, b, N, flip):
    if N<=0 or a==b:
        return
    pair = _heights(H,a,b)
    if pair is None:
        return
    f,s = pair
    height = f*a+s*b
    for x in (N*a//height, ceil_ratio(N*a,height)):
        if x<=0 or (N-f*x)%s:
            continue
        y = (N-f*x)//s
        if not (x<y and y*(f-1)<x*f):
            continue
        t = gcd(x,y)
        p,q = y//t, x//t
        P = Board(a,b,p,q,f,s,t)
        if P.delta==0:
            # The two packet widths agree, so the stacks tile the board.
            base = t*p*a
            yield Threshold(P,flip,base,0,base+1,base,base,base)
            continue
        if P.delta>0:
            base,delta,R = P.W0,P.delta,P.next_price
            E,D,C = P.thresholds()
        else:
            base,delta = t*p*a,-P.delta
            R = (a+pow(p,-1,q)*delta)//q
            E = D = C = ceil_ratio(f*t,f+s)
        if E*delta>R:
            continue
        yield Threshold(P,flip,base,delta,base+R,base+E*delta,
                        base+min(D*delta,R),base+C*delta)


def thresholds(A, B, u, v, n):
    """Return all recognized descriptions in the two orders of the walls."""
    W,H,a,b,_ = normalized(A,B,u,v,n)
    a,b = sorted((a,b))
    return tuple(dict.fromkeys(z for h,flip in ((H,False),(W,True))
                               for z in _families(h,a,b,n,flip)))


def decide(A, B, u, v, n):
    """Test the requested and nearby totals. None carries no implication."""
    W,H,a,b,_ = normalized(A,B,u,v,n)
    a,b = sorted((a,b))
    # The bar lower bound also detects two-tile losses in the article.
    upper = (W*H-footprint(W,H,a,b))//(a*b)
    if n>upper:
        return Decision(False,None,upper)
    for total in (n,n+1,n+2,n-1):
        for width,height,flip in ((W,H,False),(H,W,True)):
            for case in _families(height,a,b,total,flip):
                d = case.at(width,n)
                if d is None:
                    continue
                if d.fits and not verify(A,B,u,v,n,d.witness):
                    raise ArithmeticError("round witness failed")
                return d
    return None
