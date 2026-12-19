"""Checking and lifting short mixed-orientation packing certificates.

Only the optional search traverses small boards. The verifier and lift use
integer endpoint arithmetic, even for a seed with enormous multiplicities.
"""
from dataclasses import dataclass

from cyclic import Grid, normalized, verify_grids
from signed_bands import Strip


@dataclass(frozen=True)
class Block:
    """In mixed units tile dimensions are period by a or a by c."""
    x: int
    y: int
    wide: bool
    cols: int
    rows: int


@dataclass(frozen=True)
class Seed:
    """Two horizontal parts of lengths D and C and a vertical period c."""
    Q: int
    D: int
    C: int
    c: int
    row: int
    blocks: tuple[Block,...]


def hits(z,m,j):
    """Count i in [0,z) congruent to j modulo m."""
    return (z + m-1-j)//m


def _ordinary(sign,gap,period):
    return (gap,period) if sign==1 else (0,period-gap)


def walls(t,z):
    b = z.D+z.C
    return z.Q*b+t.sign*z.D, t.S*z.c+t.sign*t.F


def _ends(g,a,b,c):
    u,v = (b,a) if g.wide else (a,c)
    return g.x,g.y,g.x+u*g.cols,g.y+v*g.rows


def _filler(t):
    """A nonnegative filling sum for H or None."""
    j = t.H*pow(t.b,-1,t.a)%t.a
    if j*t.b>t.H:
        return None
    return (t.H-j*t.b)//t.a,j


def valid(t,E,z):
    """Check compatibility, geometry, one full row sample and reference waste."""
    if (type(t) is not Strip or not t.valid() or type(E) is not int or E<0
            or type(z) is not Seed or type(z.blocks) is not tuple
            or not all(type(v) is int for v in (z.Q,z.D,z.C,z.c,z.row))):
        return False
    a,b = t.a,t.b
    if (not 1<=z.Q<=t.Q or not 1<=z.D<=t.D or not 1<=z.C<=b-t.D
            or not t.F<z.c<=b
            or any(d%a for d in (t.Q-z.Q,t.D-z.D,b-t.D-z.C,b-z.c))
            or (z.Q!=t.Q and _filler(t) is None)):
        return False
    low,high = _ordinary(t.sign,t.F,z.c)
    if not low<=z.row<high:
        return False
    period = z.C+z.D
    ref = _ordinary(t.sign,z.D,period)[0]
    W,H = walls(t,z)
    full = W*t.S
    missed = H*z.Q
    empty = W*H
    boxes = []
    for g in z.blocks:
        if (type(g) is not Block or type(g.wide) is not bool
                or any(type(d) is not int for d in (g.x,g.y,g.cols,g.rows))
                or min(g.cols,g.rows)<1):
            return False
        x,y,r,u = _ends(g,a,period,z.c)
        if not (0<=x<r<=W and 0<=y<u<=H):
            return False
        for X,Y,R,U in boxes:
            if x<R and X<r and y<U and Y<u:
                return False
        boxes.append((x,y,r,u))
        full -= (r-x)*(hits(u,z.c,z.row)-hits(y,z.c,z.row))
        missed -= (u-y)*(hits(r,period,ref)-hits(x,period,ref))
        empty -= (r-x)*(u-y)
    return full==0 and missed==E and empty==z.D*t.F+period*E


def restore(t,E,z):
    """Lift a verified seed into normalized coordinates on the full board."""
    if not valid(t,E,z):
        raise ValueError("invalid mixed packing certificate")
    a,b = t.a,t.b
    period = z.C+z.D
    hi = _ordinary(-t.sign,z.C,period)[0]
    lo = _ordinary(t.sign,z.D,period)[0]

    def X(x):
        return (x + (t.D-z.D)*hits(x,period,hi)
                + (b-t.D-z.C)*hits(x,period,lo))

    def Y(y):
        return y+(b-z.c)*hits(y,z.c,z.row)

    grids = []
    for g in z.blocks:
        x,y,r,u = _ends(g,a,period,z.c)
        w,h = (b,a) if g.wide else (a,b)
        nc,r1 = divmod(X(r)-X(x),w)
        nr,r2 = divmod(Y(u)-Y(y),h)
        if r1 or r2:
            raise ArithmeticError("nonintegral lift")
        grids.append(Grid(X(x),Y(y),w,h,nc,nr))
    if z.Q!=t.Q:
        i,j = _filler(t)
        x = z.Q*b + t.sign*t.D
        if i:
            grids.append(Grid(x,0,b,a,t.Q-z.Q,i))
        if j:
            grids.append(Grid(x,i*a,a,b,(t.W-x)//a,j))
    if (sum(g.columns*g.rows for g in grids)*a*b+t.product+b*E != t.W*t.H
            or (grids and not verify_grids(t.W,t.H,a,b,1,grids))):
        raise ArithmeticError("lift failed")
    return tuple(grids)


def replay(A,B,side1,side2,n,t,E,z):
    """Original five positive inputs. Return a grid packing or None."""
    W,H,u,v,_ = normalized(A,B,side1,side2,n)
    if not valid(t,E,z) or (t.a,t.b)!=tuple(sorted((u,v))):
        return None
    if (W,H)!=(t.W,t.H) and (W,H)!=(t.H,t.W):
        return None
    grids = restore(t,E,z)
    if (W,H)!=(t.W,t.H):
        grids = tuple(Grid(g.y,g.x,g.h,g.w,g.rows,g.columns) for g in grids)
    return grids if verify_grids(A,B,side1,side2,n,grids) else None

class SearchLimit(Exception):
    """No inference about feasibility follows from a search limit."""


class Budget:
    """Limit visited transitions and board dimensions in demonstration runs."""
    def __init__(self, nodes=30000, extent=120):
        self.nodes = nodes
        self.extent = extent

    def tick(self):
        if self.nodes is not None:
            if self.nodes <= 0:
                raise SearchLimit("node budget reached")
            self.nodes -= 1

    def fits(self,*ns):
        if self.extent is not None and max(ns)>self.extent:
            raise SearchLimit("extent budget reached")


def _steps(state,x,W,a,b,c,row,ref,allow,budget):
    """Enumerate one column, keeping partial tiles in the outgoing state."""
    old,lost = state
    H = len(old)
    todo = [(0,tuple(max(v-1,0) for v in old),lost,())]
    while todo:
        budget.tick()
        j,out,waste,placed = todo.pop()
        while j<H and old[j]:
            j += 1
        if j==H:
            yield (out,waste),placed
            continue
        if j%c!=row and (not ref or waste<allow):
            todo.append((j+1,out,waste+int(ref),placed))
        for u,v,wide in ((a,c,False),(b,a,True)):
            if x+u<=W and j+v<=H and not any(old[j:j+v]):
                block = Block(x,j,wide,1,1)
                timers = out[:j]+(u-1,)*v+out[j+v:]
                todo.append((j+v,timers,waste,placed+(block,)))


def scan(t,E,Q,D,C,c,row,budget=None):
    """Find one seed on these particular lengths, or prove none there."""
    if budget is None:
        budget = Budget()
    z = Seed(Q,D,C,c,row,())
    if (type(t) is not Strip or not t.valid() or type(E) is not int or E<0
            or not all(type(i) is int and i>0 for i in (Q,D,C,c))
            or c<=t.F or type(row) is not int
            or row not in range(*_ordinary(t.sign,t.F,c))):
        raise ValueError("invalid scan dimensions")
    W,H = walls(t,z)
    period = D+C
    ref = _ordinary(t.sign,D,period)[0]
    budget.fits(W,H)
    empty = (0,)*H
    states = {(empty,0):None}
    for x in range(W):
        after = {}
        for state,chain in states.items():
            for k,boxes in _steps(state,x,W,t.a,period,c,row,x%period==ref,E,budget):
                if k not in after:
                    after[k] = (chain,boxes)
        if not after:
            return None
        states = after
    key = (empty,E)
    if key not in states:
        return None
    blocks = []
    node = states[key]
    while node:
        node,part = node
        blocks.extend(part)
    return Seed(Q,D,C,c,row,tuple(reversed(blocks)))


def _short_c(t,E):
    return min(t.b, t.F+E+1+(t.b-t.F-E-1)%t.a)


def _capped_power(base,exponent,limit):
    """min(base**exponent,limit), never materializing an oversized power."""
    v = 1
    while exponent:
        if exponent & 1:
            v = min(v*base,limit)
        if v==limit:
            return limit
        exponent //= 2
        base = min(limit,base*base)
    return v


def limits(t,E):
    """Return shortened c, period count bound, fixed and large part cutoffs."""
    if (type(t) is not Strip or not t.valid() or type(E) is not int or E<0):
        raise ValueError("invalid strip")
    a = t.a
    c = _short_c(t,E)
    cap = max(t.D,t.b-t.D)
    Y = t.S*c+t.sign*t.F
    T = 0
    for _ in range(3):
        # A larger count than Q, or a part longer than either original,
        # never has to be tried. Clipping these bounds also bounds the
        # intermediate bit lengths in terms of the input alone.
        base = 10*a*a*(Y+3)**4*(T+1)
        N = min(t.Q,a*(E+1)*_capped_power(base,Y+3,t.Q))
        B = ((N+1)*Y+4)*a*_capped_power(a+1,Y,cap)
        end = min(cap,T+B+a)
        if not any(T < d <= end for d in (t.D,t.b-t.D)):
            return c,N,T,end
        T = end
    raise AssertionError("three disjoint intervals for two lengths")


def find(t,E=0,budget=None):
    """Find a seed or return None after complete exclusion.

    Omit budget for a capped demonstration. Budget(None,None) removes
    both caps for the theoretical search. A cap raises SearchLimit.
    """
    if budget is None:
        budget = Budget()
    if type(t) is not Strip or not t.valid() or type(E) is not int or E<0:
        raise ValueError("invalid input")
    if _filler(t) is None and t.Q>E:
        return None
    budget.fits(t.a,t.S,t.F,E,t.S*_short_c(t,E)+t.sign*t.F)
    c,N,T,end = limits(t,E)

    def candidates(d,force=False):
        if force:
            return (d,)
        return range((d-1)%t.a+1,min(d,end)+1,t.a)

    qmin = (t.Q-1)%t.a+1
    qvals = range(qmin,min(t.Q,N)+1,t.a) if _filler(t) is not None else (t.Q,)
    for q in qvals:
        for d in candidates(t.D,t.D<=T):
            for u in candidates(t.b-t.D,t.b-t.D<=T):
                for row in range(*_ordinary(t.sign,t.F,c)):
                    z = scan(t,E,q,d,u,c,row,budget)
                    if z is not None:
                        if not valid(t,E,z):
                            raise ArithmeticError("invalid result of finite scan")
                        return z
    return None
