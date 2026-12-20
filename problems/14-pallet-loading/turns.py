"""Circle inequalities for all widths and constructive bounds for long strips.

The fast routines use integers of polynomial bit length. A one-tile
interval can remain. Resolving it by the optional search is separate.
"""
from dataclasses import dataclass, fields
from fractions import Fraction
from math import gcd

from cyclic import Grid, normalized, verify_grids
from distant import _compact
from equality import decide as at_equality
from mixed_strip import (Budget, find, restore, scan, _capped_power,
                         _ordinary, _short_c)
from period import WidthReduction, reduce_width
from signed_bands import Strip
from three import floor_hull


def _min_residue(p,t,a,lo,hi,cost=0):
    """Lexicographic minimum (cost*i + (p*i+t)%a, i) on [lo,hi]."""
    if lo>hi:
        raise ValueError("empty range")
    return min((cost*(i+lo)+p*(i+lo)+t-a*y,i+lo)
               for i,y in floor_hull(p,p*lo+t,a,hi-lo))


def _pure(s,b,a,beta,m):
    """Minimum sum of residues on positive parts <= beta of total m.

    The returned second component gives the size of all but the last part.
    """
    if not 1<=beta<a or m<=0:
        raise ValueError("positive total and 1 <= beta < a required")
    p = -s*b
    _,q = min((Fraction(p*x-a*y,x),x)
              for x,y in floor_hull(p,0,a,min(beta,m)) if x)
    u,r = divmod(m,q)
    return u*(p*q%a)+(p*r%a),q


def _cover(D,b,a):
    """Minimize the weight of one or two positive parts covering D.

    Each part x lies in [1,D] and has least positive weight congruent
    to x/b modulo a. The two returned weights use zero for an absent
    second part. The optimization uses two Euclidean hulls.
    """
    inv = pow(b,-1,a)
    _,q,k = max((Fraction(y,x+1),x+1,y)
                for x,y in floor_hull(inv,inv-1,a,D-1))
    weight,M = min(((i+D)*inv-a*f,i+D)
                   for i,f in floor_hull(k,k*D,q,D))
    copies,r = divmod(M,q)
    # The optimal partition consists of copies of q and the remainder.
    # A proper prefix cannot already cover D since weights are positive.
    if r:
        end = (r*inv-1)%a+1
    else:
        end = q*inv-k*a
    if copies==0 or weight<end:
        raise ArithmeticError("invalid covering cost")
    return (weight-end,end) if weight>end else (end,0)


@dataclass(frozen=True)
class _Way:
    cost: int
    kind: str
    index: int = 0
    copies: int = 1
    span: int = 0

    def direct(self,t):
        """Do the moves themselves allow a congruent finish?"""
        if self.kind in ("opposite","extra"):
            return True
        if self.kind=="wind":
            return (t.D+self.index*t.b)%t.a!=0
        if self.kind=="single":
            return (self.index*t.b-t.D)%t.a!=0
        return False


def _terms(t,beta):
    """Candidates under the hypotheses of the circle theorems.

    None means there is no strengthened bound or pure construction here.
    The sign is a minimizing one. All costs are additional multiples of b.
    """
    a,b,D,F,s = t.a,t.b,t.D,t.F,t.sign
    m,C = t.S-beta,b-D
    if s>0 and C==F and 0<F<a*a and 2<=m<a and 0<beta<a:
        return (_Way(0,"opposite"),)
    if not D or not F or m<=beta:
        return (_Way(0,"group"),)
    if beta<=0 or beta>=a:
        return None
    least,q = _pure(s,b,a,beta,m)
    if least<=F:
        return (_Way(0,"split",q),)
    tau,z = _min_residue(s*b,0,a,1,m-1)
    ways = [_Way(C-F,"opposite")]
    if s<0:
        ways.append(_Way(D,"extra"))
    strict = F<a and m<a and _min_residue(-s*b,0,a,1,m-1)[0]>F
    forward = s>0 and strict and min(z,m-z)<=beta
    if s>0 and D%a==0:
        return (_Way(0,"wind",0),)
    if (s<0 and z<=beta) or (s>0 and not forward):
        # The lower slope of each sample is realized by a joint move.
        L,k = _min_residue(-s*b,0,a,1,beta)
        t0,j = _min_residue(s*b,0,a,1,beta)
        n,r1 = divmod(m*L-k*F,a)
        q,r2 = divmod(m*t0+j*F,a)
        if min(n,q)<=0 or r1 or r2 or k*q+j*n!=m:
            raise ArithmeticError("inconsistent sample slopes")
        if s>0 and D>=a and (q//2)*L>=n*t0:
            # Two positive groups supply the height for two filled gaps.
            return (_Way(0,"bridge",k,q,j),)
        if s<0 or D<a and min(D,a-D,C-F,n*t0)<=_min_residue(-b,0,a,1,m)[0]:
            if s>0:
                ways.append(_Way(min(D,a-D),"wind",0))
            return (*ways,_Way(n*t0,"mixed",j,n,q))
    if not strict:
        return None

    h,r = m-z,m-beta
    if m*tau+z*F!=a:
        raise ArithmeticError("nonadjacent fractions")
    if z<=beta:
        count = (r+z-1)//z
        ways.append(_Way(count*tau,"mixed",z,count))
    elif h<=beta and (s>0 or r<=2*h):
        count = (r+h-1)//h
        ways.append(_Way(count*(F+tau)-F,"mixed",-h,count))
        if s<0:
            val,v = min(_min_residue(i*b,-i*D,a,1,a,tau) for i in (-1,1))
            ways.append(_Way(val,"single",v,1,h))
            x,y = _cover(D,b,a)
            if y and x+y<=a:
                ways.append(_Way((x+y)*tau,"pair",x,y,h))
    else:
        return None
    if s>0:
        val,v = min(_min_residue(i*b,i*D,a,0,m-1,F) for i in (-1,1))
        ways.append(_Way(val,"wind",v))
    return tuple(ways)


def _mixed(t,beta,way):
    """(joint bands, rows, horizontal shift, copies), larger sizes first."""
    m,s,a,b = t.S-beta,t.sign,t.a,t.b
    j,c = abs(way.index),way.copies
    count = way.span or 1
    k,left = divmod(m-j*c,count)
    if left or not 1<=min(j,k)<=max(j,k)<=beta:
        raise ArithmeticError("mixed height partition")
    shift,other = s*t.D,-s*(b-t.D)
    sign = s
    if way.index>0:
        shift,other = other,shift
        sign = -s
    h = (j*b+sign*(-sign*j*b%a))//a
    rows = (t.H-beta*b)//a
    height,left = divmod(rows-c*h,count)
    if left:
        raise ArithmeticError("mixed row counts")
    return sorted(((j,h,shift,c),(k,height,other,count)),reverse=True)


def _bridge(t,beta,w):
    """Rows A, B, C in this order. Each record gives bands, rows per
    copy, shift in the middle stage, and number of copies.
    """
    k,q,z = w.index,w.copies,w.span
    n,left = divmod(t.S-beta-q*k,z)
    if left or n<=0 or min(k,z)<=0 or max(k,z)>beta or q<2:
        raise ArithmeticError("bridge partition")
    r = t.D%t.a
    pos = (k*t.b+t.a-1)//t.a
    neg = (z*t.b)//t.a
    return ((k,pos,r,q//2),(z,neg,r-t.a,n),(k,pos,t.D-t.a,q-q//2))


def _unit_tail(t,beta,w):
    """Enough displacement in the final size-one group to settle the bands."""
    if w.kind!="mixed":
        return False
    k,_,d,n = _mixed(t,beta,w)[-1]
    return k==1 and abs(d)*n>=t.a*beta


def _choice(t,beta):
    options = _terms(t,beta)
    if options:
        return min(options,key=lambda w: (w.cost,not w.direct(t),
                                          not _settled(t,beta,w),
                                          not _unit_tail(t,beta,w),w.index))
    return None


def _number(t,e):
    return (t.W*t.H-t.product-e*t.b)//(t.a*t.b)


def _parts(W,H,a,b):
    alpha = H*pow(a,-1,b)%b
    beta = (H-alpha*a)//b
    if beta<0:
        return None
    s = 1 if not (W%b and H%b) or W%b+H%b<=b else -1
    return Strip(W,H,a,b,s),alpha,beta


def _short(W,H,a,b):
    if a<2 or min(W,H)<b:
        return None
    info = _parts(W,H,a,b)
    if not info:
        return None
    t,alpha,beta = info
    if not (0<beta<a and t.F and t.D and t.S>2*beta):
        return None
    w = _choice(t,beta)
    if w and w.cost>0:
        return _number(t,w.cost)
    return None


def circle_upper(A,B,u,v):
    """An upper count in either axis order. None gives no extra test."""
    W,H,a,b,_ = _compact(A,B,u,v)
    z = [_short(W,H,a,b),_short(H,W,a,b)]
    return min((x for x in z if x is not None),default=None)


@dataclass(frozen=True)
class Circle:
    """Integer arithmetic certificate for a count interval on a long strip."""
    W: int
    H: int
    a: int
    b: int
    sign: int
    alpha: int
    beta: int
    minimum: int
    kind: str
    index: int
    copies: int
    span: int
    error: int
    lower: int
    upper: int

    @property
    def strip(self):
        return Strip(self.W,self.H,self.a,self.b,self.sign)


def _settled(t,beta,w):
    """Check the final phases before requesting a return walk.

    Each pair (k,d) adds d to the first k vertical phases. Repeated
    identical shifts in a pure partition have already been combined.
    """
    s,b,a,D,m,j = t.sign,t.b,t.a,t.D,t.S-beta,w.index
    if w.kind=="group":
        effects = [(m,-s*D)] if D else []
    elif w.kind=="convert":
        beta -= a
        effects = [(1,-s*m*D)]
    elif w.kind=="split":
        z,r = divmod(m,j)
        effects = [(j,-s*z*D),(r,-s*D)]
    elif w.kind=="bridge":
        effects = [(k,-n*d) for k,_,d,n in _bridge(t,beta,w)]
    elif w.kind=="mixed":
        effects = [(k,-n*d) for k,_,d,n in _mixed(t,beta,w)]
    elif w.kind=="wind":
        effects = []
    elif w.kind=="single":
        effects = [(w.span,D)]
    elif w.kind=="pair":
        x = (D-j*b)%a
        y = (D-w.copies*b)%a
        effects = [(m-2*w.span,x+y-D),(w.span,x+y)]
    else:
        return False
    cuts = (0,*(k for k,_ in effects))
    return all((t.W-sum(d for k,d in effects if h<k))%a==0
               for h in cuts if h<beta)


def _long(W,H,a,b,indices=None):
    if not (4<=a<b<=H<3*a*b and b//a>=4*a*a and W>=800*a**4*b):
        return None
    info = _parts(W,H,a,b)
    if not info:
        return None
    t,alpha,beta = info
    if beta<=0:
        return None
    small = alpha < b//a + a*beta
    if small and beta<a:
        return None
    if indices is None:
        w = _choice(t,beta)
        if w is None:
            return None
    else:
        k,z,q = indices
        m = t.S-beta
        if not (all(type(i) is int for i in indices) and t.sign==1
                and 1<=beta<m<a and t.D>=a and t.F>0
                and 1<=k<=beta and 1<=z<=beta and 2<=q<m):
            return None
        n,rem = divmod(m-q*k,z)
        L,tau = -k*b%a,z*b%a
        if rem or n<1 or t.F!=q*L-n*tau or n*tau>(q//2)*L:
            return None
        w = _Way(0,"bridge",k,q,z)
    e = w.cost+(t.error-w.cost)%a
    upper = _number(t,e)
    exact = w.direct(t) or e>w.cost
    if small:
        w = _Way(0,"shorten" if beta==a else "convert")
        exact |= beta==a
    if not exact and t.product:
        exact = _settled(t,beta,w) or _unit_tail(t,beta,w)
    lower = upper-int(not exact)
    if not exact and not t.product:
        if W%a==0 or H%a==0:
            lower = upper
            w = _Way(0,"perfect")
        else:
            upper = lower
            e += a
    return Circle(W,H,a,b,t.sign,alpha,beta,w.cost,w.kind,w.index,w.copies,w.span,e,lower,upper)


def circle(A,B,u,v):
    """Return a verified range by arithmetic, without any search."""
    W,H,a,b,_ = _compact(A,B,u,v)
    return _long(W,H,a,b)


def bridge(A,B,u,v,k,z,q):
    """Check proposed group sizes and multiplicity for the two filled gaps.

    The number of middle copies is determined by the height. Distinct
    valid choices can have different terminal phases.
    """
    W,H,a,b,_ = _compact(A,B,u,v)
    return _long(W,H,a,b,(k,z,q))


def verify_circle(A,B,u,v,n,c):
    """Verify the strip and the guaranteed count using binary arithmetic."""
    normalized(A,B,u,v,n)
    if (type(c) is not Circle or n<=0
            or any(type(getattr(c,f.name)) is not f.type for f in fields(Circle))):
        return False
    if c.kind=="bridge":
        expected = bridge(A,B,u,v,c.index,c.span,c.copies)
    else:
        expected = circle(A,B,u,v)
    return c==expected and n<=c.lower


def exact_circle(A,B,u,v,budget=None):
    """On the circle() domain, complete with Budget(None,None).

    A finite search budget may raise SearchLimit and never yields a
    rejection on exhaustion.
    """
    plan = circle(A,B,u,v)
    if plan is None:
        raise ValueError("outside the long-strip arithmetic tests")
    if plan.lower==plan.upper:
        return plan.upper
    if not plan.error:
        yes = at_equality(plan.W,plan.H,plan.a,plan.b,plan.upper,budget)
    else:
        yes = last_grids(A,B,u,v,budget) is not None
    return plan.upper if yes else plan.lower


def last_grids(A,B,u,v,budget=None):
    """Search for grids at the unresolved upper endpoint.

    Requires a one-count interval. Return None on a complete exclusion,
    and raise SearchLimit if a finite budget runs out. For zero error
    this witness search can be much larger than the equality decision.
    """
    c = circle(A,B,u,v)
    if c is None or c.upper==c.lower:
        raise ValueError("a remaining upper count is required")
    if budget is None:
        budget = Budget()
    options = [c.strip]
    if not c.error and c.strip.D+c.strip.F==c.b:
        options.append(Strip(c.W,c.H,c.a,c.b,-c.sign))

    def recover(t,seed):
        out = restore(t,c.error,seed)
        if _compact(A,B,u,v)[4]:
            out = tuple(Grid(g.y,g.x,g.h,g.w,g.rows,g.columns) for g in out)
        if not verify_grids(A,B,u,v,c.upper,out):
            raise ArithmeticError("upper count on original inputs")
        return out

    # The smallest positive length in each congruence class gives a
    # useful first trial. Its failure by itself excludes nothing.
    for t in options:
        q,d,r = ((x-1)%c.a+1 for x in (t.Q,t.D,c.b-t.D))
        h = _short_c(t,c.error)
        row = _ordinary(t.sign,t.F,h)[0]
        z = scan(t,c.error,q,d,r,h,row,budget)
        if z is not None:
            return recover(t,z)
    for t in options:
        z = find(t,c.error,budget)
        if z is not None:
            return recover(t,z)
    return None


def arc_grids(A,B,u,v):
    """Four grids for the exact family with normalized height 148."""
    W,H,a,b,_ = normalized(A,B,u,v,1)
    if sorted((a,b))!=[18,29]:
        return None
    flip = W==148
    if flip:
        W,H = H,W
    j,r = divmod(W-131,522)
    if H!=148 or j<0 or r:
        return None
    boxes = [Grid(0,0,29,18,2,8),Grid(58,0,18,29,4,5)]
    if j:
        boxes.extend((Grid(131,0,29,18,18*j,5),Grid(131,90,18,29,29*j,2)))
    if flip:
        boxes = [Grid(g.y,g.x,g.h,g.w,g.rows,g.columns) for g in boxes]
    if not verify_grids(A,B,u,v,36+148*j,boxes):
        raise ArithmeticError("failed to restore the four grids")
    return tuple(boxes)


def _slot_limit(a,S,F,E,D,b,Q):
    """A safe quotient for the one-slot reduction, clipped at Q.

    A single empty interval in the cutoff sequence fixes T. Clip
    intermediate powers at the bounds that are relevant for comparisons.
    """
    size = 2+a+F+E
    if b<=4*size**2:
        return Q
    T = 0
    for _ in range(3):
        N = _capped_power(100*(size+1)**4*(T+1),30*(size+1),Q)
        R = 100*(N+2*E+2+size+1)
        limit = _capped_power(R,20,Q)
        if limit>=Q:
            return Q
        top = min(b,T+_capped_power(R,200*(S+1),b)+1)
        if not any(T<n<=top for n in (D,b-D)):
            return limit
        T = top
    raise ArithmeticError("three disjoint intervals cannot all contain a part")


def one_slot_core(W,H,a,b):
    """Equivalent width and exact tile credit for the one-slot class.

    Use positive normalized, coprime lengths in the indicated order.
    The height has already been compacted. The output still requires
    an optimum packing of the smaller board.
    """
    if (not all(type(v) is int for v in (W,H,a,b)) or
            not 1<a<b<=min(W,H) or gcd(a,b)!=1):
        raise ValueError("positive normalized board and coprime sides required")
    U = (H*pow(a,-1,b)%b)*a
    beta = (H-U)//b
    if not (0<=beta<a and b<U<2*b):
        raise ValueError("not a one-slot filling")
    F = U-b
    Q,D = divmod(W,b)
    J = _slot_limit(a,beta+1,F,F+16*a*a,D,b,Q)
    count = max(reduce_width(W,H,a,b).removed_periods,(Q-J)//a)
    return WidthReduction(W-a*b*count,H,a*b,count)
