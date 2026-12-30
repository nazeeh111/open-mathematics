"""Exact orientation counts for one rectangular hole at a fixed position.

spectrum(W,H,a,b,hole) returns every attainable count as a Spectrum
(first,last,step), or None. pack(W,H,a,b,k,hole) returns a verified Plan
or None. Both use integers and hole=(x,y,width,height), with x,y measured
from the lower left. The longer tile side is horizontal in the counted
orientation. Equal sides allow arbitrary labels.

The arithmetic works on binary dimensions. The companion modules
one_hole_splits and sliding_hole handle the earlier cases.
"""
from dataclasses import dataclass
from math import gcd

from one_hole_splits import Plan, Spectrum
import one_hole_splits as signed
import sliding_hole


GRID_LIMIT = 20


def verify(W,H,a,b,k,plan,hole,*,max_grids=GRID_LIMIT):
    """Check the prescribed geometry, counts and grid bound alone."""
    if hole is None:
        return False
    return signed.verify(W,H,a,b,k,plan,hole,max_grids=max_grids)


def _digit(z,a,b):
    """The least i≥0 with ai ≡ z (mod b)."""
    return z*pow(a,-1,b)%b


def _length(z,a,b):
    return a*_digit(z,a,b)


def _fillable(z,a,b):
    return z>=_length(z,a,b)


def _periods(z,a,b):
    return (z-_length(z,a,b)-_length(z,b,a))//(a*b)


def _take(total,first,second):
    left = min(total,first)
    right = total-left
    if not 0<=left<=first or not 0<=right<=second:
        raise ArithmeticError("insufficient strip capacity")
    return left,right


class _Builder:
    def __init__(self,W,H,a,b,need):
        self.a,self.b = a,b
        self.box = (0,0,W,H)
        self.grids = []
        self.need = need

    def grid(self,x,y,width,height,horizontal):
        if width<0 or height<0:
            raise ArithmeticError("negative grid size")
        if not width or not height:
            return
        s,t = (self.b,self.a) if horizontal else (self.a,self.b)
        if width%s or height%t:
            raise ArithmeticError("incompatible grid dimensions")
        self.grids.append((x,y,width,height,s,t))


    def trim(self,pair,columns,horizontal):
        """Fill strips at opposite sides and update the remaining box."""
        x,y,u,v = self.box
        l,r = pair
        if columns:
            self.grid(x,y,l,v-y,horizontal)
            self.grid(u-r,y,r,v-y,horizontal)
            self.box = x+l,y,u-r,v
        else:
            self.grid(x,y,u-x,l,horizontal)
            self.grid(x,v-r,u-x,r,horizontal)
            self.box = x,y+l,u,v-r

    def bank(self,x,y,width,height,low,high,columns=False):
        """Use two fixed strips and a rectangular array of free squares."""
        p = self.a*self.b
        fixed,along = (height,width) if columns else (width,height)
        if not fixed or not along:
            return
        if fixed%p or along<low+high or (along-low-high)%p:
            raise ArithmeticError("bad square bank")
        across = fixed//p
        used = min(self.need,across*((along-low-high)//p))
        self.need -= used
        whole,tail = divmod(used,across)
        cut = low+whole*p

        def patch(w,z,q,t,horizontal):
            if columns:
                self.grid(x+z,y+w,t,q,horizontal)
            else:
                self.grid(x+w,y+z,q,t,horizontal)

        patch(0,0,fixed,cut,True)
        if tail:
            patch(0,cut,p*tail,p,True)
            patch(p*tail,cut,fixed-p*tail,p,False)
            cut += p
        patch(0,cut,fixed,along-cut,False)

    def outer_banks(self,pair,low,high,columns):
        x,y,u,v = self.box
        l,r = pair
        if columns:
            self.bank(x,y,l,v-y,low,high)
            self.bank(u-r,y,r,v-y,low,high)
            self.box = x+l,y,u-r,v
        else:
            self.bank(x,y,u-x,l,low,high,True)
            self.bank(x,v-r,u-x,r,low,high,True)
            self.box = x,y+l,u,v-r

    def finish(self):
        if self.need or len(self.grids)>GRID_LIMIT:
            raise ArithmeticError("grid accounting error")
        return tuple(self.grids)

@dataclass(frozen=True)
class _Frame:
    a: int
    b: int
    X: int
    Y: int
    M: int
    N: int
    m: int
    n: int
    l: int
    r: int
    d: int
    u: int
    sign: int
    counts: Spectrum


def _frame(W,H,a,b,L,D,w,h,sign):
    """Working dimensions. The tile sides need not be sorted."""
    R,U = W-w-L,H-h-D
    if min(L,D,R,U)<0 or (W*H-w*h)%(a*b):
        return None
    if not all(_fillable(z,a,b) for z in (L,R,D,U,W,H)):
        return None
    if W%a and H%a:
        return None

    def length(z):
        return a*(sign*z*pow(a,-1,b)%b)

    X,Y = length(w),length(h)
    neg = sign<0
    l,r = (L-neg*X)//b,(R-neg*X)//b
    d,u = (D-neg*Y)//b,(U-neg*Y)//b
    M,N = (W-X)//b,(H-Y)//b
    m,n = (w-sign*X)//b,(h-sign*Y)//b
    if (min(l,r,d,u,M,N,m)<0 or n<=-a or m%a or M!=l+r+m or N!=d+u+n
            or (M%a and N%a)):
        raise ArithmeticError("inconsistent sign reduction")
    C = m//a
    T,rho = divmod(l+r,a)
    phi = l%a + r%a >= a
    F,J,G = N//a,-(-n//a),d//a+u//a
    if phi and F<J:
        return None
    first = (Y//a)*(M-sign*m)+b*((rho*N)//a)
    lo = first+a*b*phi*J
    hi = first+a*b*(T*F+C*(min(G,F-J) if phi else G))
    if not 0<=lo<=hi<=(W*H-w*h)//(a*b):
        raise ArithmeticError("invalid count bounds")
    return _Frame(a,b,X,Y,M,N,m,n,l,r,d,u,sign,Spectrum(lo,hi,a*b))


def _grids(ctx,k):
    if k not in ctx.counts:
        return None
    a,b,X,Y = ctx.a,ctx.b,ctx.X,ctx.Y
    M,N,m,n = ctx.M,ctx.N,ctx.m,ctx.n
    l,r,d,u = ctx.l,ctx.r,ctx.d,ctx.u
    neg = ctx.sign<0
    W,H = X+b*M,Y+b*N
    p = a*b
    ll,x = divmod(l,a)
    rr,y = divmod(r,a)
    split = x+y>=a
    rho = (x+y)%a
    left,right = (rho,0) if split else (x,y)
    lam,mu = x-left,y-right
    if lam+mu!=a*split:
        raise ArithmeticError('inconsistent split widths')
    need = (k-ctx.counts.first)//p

    d1 = u1 = 0
    if split:
        J,F = -(-n//a),N//a
        extra = min(need,F-J)
        need -= extra
        layers = N-a*(J+extra)
        d1 = min(d%a if J+extra==F else d,layers)
        u1 = layers-d1
        if u1>u:
            d1,u1 = layers-u,u
        if not (0<=d1<=d and 0<=u1<=u):
            raise ArithmeticError('inconsistent gap caps')

    builder = _Builder(W,H,a,b,need)
    grid = builder.grid

    def bank(x,y,width,height,fixed):
        builder.bank(x,y,width,height,fixed,(height-fixed)%p)

    # Full outer banks and the residual width carried straight through.
    bank(0,0,p*ll,H,Y)
    bank(W-p*rr,0,p*rr,H,Y)
    grid(p*ll,0,b*left,H,True)
    grid(W-p*rr-b*right,0,b*right,H,True)

    # The two leftover side widths sum to either zero or a full period.
    middle = b*l
    width = X+b*m
    low,high = b*d1,H-b*u1
    grid(middle-b*lam,low,b*lam,high-low,True)
    grid(middle+width,low,b*mu,high-low,True)
    grid(middle-b*lam,0,width+b*(lam+mu),low,False)
    grid(middle-b*lam,high,width+b*(lam+mu),H-high,False)

    # The remaining area is either two rectangles or four arms.
    D,E = neg*Y+b*d,neg*Y+b*d+ctx.sign*Y+b*n
    if neg:
        bank(middle,low,b*m,D-low,Y)
        grid(middle+b*m,low,X,E-low,False)
        bank(middle+X,E,b*m,high-E,Y)
        grid(middle,D,X,high-D,False)
    else:
        grid(middle,low,X,D-low,False)
        bank(middle+X,low,b*m,D-low,0)
        grid(middle,E,X,high-E,False)
        bank(middle+X,E,b*m,high-E,0)
    if len(builder.grids)>16:
        raise ArithmeticError("active-modulus grid bound exceeded")
    return builder.finish()



def _period(W,H,a,b,L,D,w,h,k):
    """The hole width is a multiple of the tile area."""
    p = a*b
    R,U = W-L-w,H-D-h
    X = lambda z: _length(z,b,a)
    Y = lambda z: _length(z,a,b)
    r,s = X(W)//b,Y(W)//a
    C,T = w//p,_periods(W-w,a,b)
    F = _periods(H,a,b)
    A = X(L)+X(R)>X(W)
    B = Y(L)+Y(R)>Y(W)

    # The central columns must pay for their two separate intervals.
    # In two residue classes they can require one extra full period.
    y = [Y(D),Y(U)]
    x = [X(D),X(U)]
    g = [_periods(z,a,b) for z in (D,U)]
    for totals,extra in ((y,B and sum(y)<Y(H)),(x,A and sum(x)<X(H))):
        if extra:
            if not any(g):
                return None
            index = 0 if g[0] else 1
            totals[index] += p
            g[index] -= 1

    lam = (h+sum(y)+X(-h)-Y(H))//p
    mu = (h+sum(x)+Y(-h)-X(H))//p
    first = r*H//a+T*Y(H)+C*sum(y)+A*p*lam
    vertical = s*H//b+T*X(H)+C*sum(x)+B*p*mu
    last = (W*H-w*h)//p-vertical
    span = Spectrum(first,last,p)
    if k is None:
        return span
    if k not in span:
        return None


    # Spend first on the horizontal pair, then the exterior and central
    # square arrays, finally on the vertical pair in the reverse layout.
    steps = (k-first)//p
    begin,end = A*(F-lam),B*(F-mu)
    outside = (T-A-B)*F
    banks = outside+C*sum(g)
    if begin<0 or end<0 or p*(begin+banks+end)!=last-first:
        raise ArithmeticError("inconsistent period bounds")
    high_layout = steps>begin+banks
    capV = X(H)*A
    capH = Y(H)*B
    if steps<begin:
        capV += p*(begin-steps)
        x = [z+p*t for z,t in zip(x,g)]
        need = 0
    elif high_layout:
        capH += p*(steps-begin-banks)
        y = [z+p*t for z,t in zip(y,g)]
        need = outside
    else:
        need = steps-begin
    builder = _Builder(W,H,a,b,need)
    builder.outer_banks(tuple(p*_periods(z,a,b) for z in (L,R)),Y(H),X(H),True)

    pairs = []
    for fn,horizontal in ((X,True),(Y,False)):
        sides = fn(L),fn(R)
        fixed = _take(fn(W),*sides)
        builder.trim(fixed,True,horizontal)
        pairs.append(tuple(v-t for v,t in zip(sides,fixed)))
    xcaps,ycaps = _take(capV,*x),_take(capH,*y)
    for index in ((1,0) if high_layout else (0,1)):
        builder.trim((xcaps,ycaps)[index],False,index==1)
        builder.trim(pairs[index],True,index==0)

    left,bottom,right,top = builder.box
    if (left,right)!=(L,L+w):
        raise ArithmeticError("incorrect central column bounds")
    for i,(low,high) in enumerate(((bottom,D),(D+h,top))):
        builder.bank(L,low,w,high-low,y[i]-ycaps[i],x[i]-xcaps[i])
    return builder.finish()



def _crossed(W,H,a,b,L,D,w,h,k):
    """Fill the hole conceptually by a designated a by b grid."""
    p = a*b
    R,U = W-L-w,H-D-h
    rx = lambda z: _digit(z,b,a)
    sy = lambda z: _digit(z,a,b)
    r,s,i,j = rx(W),sy(W),sy(H),rx(H)
    T,F = _periods(W,a,b),_periods(H,a,b)
    q,t = (w+p-1)//p,(h+p-1)//p
    A = rx(L)+rx(R)>r
    B = sy(D)+sy(U)>i
    u = (sy(L)+sy(R)+w//a-s)//b
    v = (rx(D)+rx(U)+h//b-j)//a
    dx,dy = max(u,q*B),max(v,t*A)
    if T<dx+A or F<dy+B:
        return None
    base = r*H//a+T*a*i
    first = base+p*(A*t+B*q+A*B)
    last = base+p*(T*F-dx*dy)
    span = Spectrum(first,last,p)
    if k is None:
        return span
    if k not in span:
        return None

    # Start with the shortest vertical strips allowed in the large case.
    # Extra full periods can be spent on the exterior square arrays.
    increase = (k-first)//p
    optional = B*(dx-q),A*(dy-t)
    remove = _take(max(0,sum(optional)-increase),*optional)
    builder = _Builder(W,H,a,b,max(0,increase-sum(optional)))

    # Extract the exterior square arrays. A required correction in dx
    # or dy uses one available full period in the two margins.
    pairs = []
    for sides,extra,fn,fixed,low,high,columns in (
            ((L,R),dx-u,rx,r,a*i,b*j,True),
            ((D,U),dy-v,sy,i,b*r,a*s,False)):
        periods = tuple(_periods(z,a,b) for z in sides)
        adjust = _take(extra,*periods)
        widths = tuple(p*(n-c) for n,c in zip(periods,adjust))
        builder.outer_banks(widths,low,high,columns)


        # The two horizontal pads together have width pA or height pB.
        # The balance consists of vertical pads measured in a or b units.
        unit = b if columns else a
        horizontal = tuple(unit*fn(z) for z in sides)
        forced = _take(unit*fixed,*horizontal)
        hh = tuple(n-c for n,c in zip(horizontal,forced))
        vv = tuple(z-n-c for z,n,c in zip(sides,widths,horizontal))
        pairs.append((forced,hh,vv))

    for index,(forced,_,_) in enumerate(pairs):
        builder.trim(forced,index==0,True)
    for index,(_,_,vv) in enumerate(pairs):
        amount = (B*a*s,A*b*j)[index]+p*remove[index]
        builder.trim(_take(amount,*vv),index==0,False)
    for index,(_,hh,_) in enumerate(pairs):
        builder.trim(hh,index==0,True)

    # The core is vertical except for the prescribed vacancy.
    left,bottom,right,top = builder.box
    builder.trim((L-left,right-L-w),True,False)
    builder.trim((D-bottom,top-D-h),False,False)
    if builder.box!=(L,D,L+w,D+h):
        raise ArithmeticError("incorrect final vacancy")
    return builder.finish()

def _toggle(record,flip):
    if not flip:
        return record
    x,y,w,h,*rest = record
    return (y,x,h,w,*reversed(rest))


def _solve(W,H,a,b,hole,k):
    if any(type(t) is not int or t<=0 for t in (W,H,a,b)):
        raise ValueError("expected positive integer dimensions")
    if type(hole) is not tuple or len(hole)!=4 or any(type(t) is not int for t in hole):
        raise ValueError("expected four integer hole fields")
    x,y,w,h = hole
    if not (0<=x<x+w<=W and 0<=y<y+h<=H):
        raise ValueError("hole outside board")
    a,b = sorted((a,b))
    g = gcd(a,b)
    total,rem = divmod(W*H-w*h,a*b)
    if rem or (k is not None and not 0<=k<=total):
        return None

    def convert(counts,turn):
        if not turn:
            return counts
        return Spectrum(total-counts.last,total-counts.first,counts.step)

    def done(grids,flip=False,scale=1):
        if grids is None:
            return None
        plan = Plan(hole,tuple(tuple(z*scale for z in _toggle(t,flip)) for t in grids))
        if not verify(W,H,a,b,k,plan,hole,max_grids=GRID_LIMIT):
            raise ArithmeticError("invalid geometric certificate")
        return plan

    if W==w or H==h:
        flip = W!=w
        L,D,w1,h1 = _toggle(hole,flip)
        lookup = sliding_hole.line(H if flip else W,W if flip else H,a,b,w1,h1,D)
        if lookup is None:
            return None
        if k is None:
            return convert(lookup.counts,flip)
        plan = lookup.pack(total-k if flip else k)
        return done(plan.grids,flip) if plan else None
    if g>1:
        if any(v%g for v in (W,H,x,y,w,h)):
            return None
        reduced = tuple(z//g for z in hole)
        ans = _solve(W//g,H//g,a//g,b//g,reduced,k)
        return done(ans.grids,scale=g) if k is not None and ans else ans

    active = tuple(t for t in (a,b) if w%t and h%t)
    if all(t==1 or t in active for t in (a,b)):
        if k is None:
            return signed.spectrum(W,H,a,b,hole)
        return signed.pack(W,H,a,b,k,hole)

    if not all(_fillable(z,a,b) for z in (W,H,x,y,W-x-w,H-y-h)):
        return None
    if any(W%m and H%m for m in (a,b) if m not in active):
        return None

    if not active:
        # Both corner tables vanish. Either one side is a full period,
        # or the two sides are multiples in complementary directions.
        period = not (w%(a*b) and h%(a*b))
        flip = (w%(a*b)!=0) if period else (w%a!=0)
        A,B = (H,W) if flip else (W,H)
        sides = _toggle(hole,flip)
        routine = _period if period else _crossed
        result = routine(A,B,a,b,*sides,total-k if flip and k is not None else k)
        if result is None:
            return None
        return convert(result,flip) if k is None else done(result,flip)

    # Normalize the inactive side to divide the hole width.
    for swap in (False,True):
        u,v = (b,a) if swap else (a,b)
        if u in active:
            continue
        flip = w%u!=0
        A,B = (H,W) if flip else (W,H)
        L,D,c,d = _toggle(hole,flip)
        R,U = A-L-c,B-D-d
        if all(z%v==0 for z in (L,R,D,U)):
            sign = 1
        elif v in active and all(z%v==0 for z in (L+c,R+c,D+d,U+d)):
            sign = -1
        elif v in active:
            return None
        else:
            continue
        ctx = _frame(A,B,u,v,L,D,c,d,sign)
        if ctx is None:
            return None
        turn = flip!=swap
        if k is None:
            return convert(ctx.counts,turn)
        return done(_grids(ctx,total-k if turn else k),flip)
    raise ArithmeticError("missing normalized sign")


def spectrum(W,H,a,b,hole):
    """Return the entire count progression for this origin, or None."""
    return _solve(W,H,a,b,hole,None)


def pack(W,H,a,b,k,hole):
    """Return a Plan of at most twenty grids, or None if k is impossible."""
    if type(k) is not int or k<0:
        raise ValueError("expected a nonnegative integer count")
    return _solve(W,H,a,b,hole,k)
