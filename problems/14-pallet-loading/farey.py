"""Upper bounds and compressed staircases for arbitrary binary pallets.

Horizontal tiles have dimensions b by a (a < b).  Each run of layers is
a triple (reserve width in b, total horizontal slots, multiplicity).
The certificate checker does not optimize or enumerate the layers.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import gcd

from cyclic import Grid, normalized
from integer_strip import maximize
from period import fitting_height
from three import _parts, floor_hull


def _join(runs):
    """Combine neighboring equal values."""
    out = []
    for z, n in runs:
        if n:
            if out and z == out[-1][0]:
                n += out.pop()[1]
            out.append((z,n))
    return tuple(out)


def _conjugate(widths):
    """Convert runs of row lengths to runs of column heights."""
    remaining = sum(n for j,n in widths)
    out = []
    start = 0
    for length, n in reversed(widths):
        if length > start:
            out.append((remaining, length-start))
        start = length
        remaining -= n
    return tuple(out)


def _align(reserve, high):
    i = j = m = n = 0
    while i < len(reserve):
        x, r = reserve[i]
        y, s = high[j]
        d = min(r-m, s-n)
        yield x, y, d
        m += d
        n += d
        if m == r:
            i += 1
            m = 0
        if n == s:
            j += 1
            n = 0


@dataclass(frozen=True)
class BandPlan:
    W: int
    H: int
    a: int
    b: int
    runs: tuple
    transpose: bool = False

    def _reserve(self):
        widths = _join((c,r) for c,z,r in self.runs)
        return _conjugate(widths)

    @property
    def vertical(self):
        first = sum(n*((self.W-g*self.b)//self.a) for g,z,n in self.runs)
        second = sum(n*((self.W-z*self.b)//self.a) for g,z,n in self.runs)
        return min(first-self.W//self.a, second)

    @property
    def count(self):
        tail = self.H%self.b%self.a
        fill = sum(w*((d*self.b+tail)//self.a) for d,w in self._reserve())
        upper = sum(n*(z-g) for g,z,n in self.runs)
        return self.vertical+fill+(self.H%self.b//self.a)*upper

    @property
    def slots(self):
        return len(self._reserve())+3*(self.H//self.b+1)

    def _layer(self, i):
        """Evaluate the recurrence by iterating over runs, including changes
        in the vertical tile count within a run of identical layer data.
        """
        remaining = self.vertical
        start = previous = left = 0
        for g,z,n in self.runs:
            skip = g*self.b
            cap = (self.W-skip)//self.a
            f = (self.W-z*self.b)//self.a
            full = min(n, remaining//f) if f else n
            rem = remaining-full*f
            partial = int(full<n and rem>0)
            for size,y in ((full,f), (partial,rem), (n-full-partial,0)):
                if not size:
                    continue
                first = max(0, left+y-previous)
                if i < start+size:
                    l = max(0, first+(i-start)*(y-cap))
                    return skip, z-g, l, y-l
                left = max(0, first+(size-1)*(y-cap))
                previous = cap
                remaining -= y*size
                start += size
        raise IndexError(i)

    def grid_at(self, index):
        """Reserve grids from the left, followed by three slots per layer."""
        if type(index) is not int or not 0<=index<self.slots:
            raise IndexError(index)
        reserve = self._reserve()
        a,b = self.a,self.b
        tail = self.H%b%a
        if index<len(reserve):
            d,w = reserve[index]
            x = b*sum(r for _,r in reserve[:index])
            g = Grid(x,0,b,a,w,(d*b+tail)//a)
        else:
            i,j = divmod(index-len(reserve),3)
            off,wide,l,r = self._layer(i)
            t = self.H%b
            if j==0:
                g = Grid(off,i*b+tail,a,b,l,1)
            elif j==1:
                g = Grid(off+l*a,i*b+tail,b,a,wide,t//a)
            else:
                g = Grid(self.W-r*a,(i-1)*b+t,a,b,r,1)
        if not g.columns or not g.rows:
            return None
        if self.transpose:
            return Grid(g.y,g.x,g.h,g.w,g.rows,g.columns)
        return g


def verify_bands(A,B,a,b,n,plan):
    """Accept only canonical-sized run lists, without trusting a count."""
    W,H,a,b,_ = normalized(A,B,a,b,n)
    a,b = sorted((a,b))
    if (type(plan) is not BandPlan or type(plan.transpose) is not bool or
            not all(type(v) is int for v in (plan.a,plan.b,plan.W,plan.H))
            or (plan.a,plan.b)!=(a,b) or type(plan.runs) is not tuple or
            not 1<=len(plan.runs)<=12):
        return False
    if plan.transpose:
        W,H = H,W
    if not (a<b<=plan.H<=H and b<=plan.W<=W):
        return False
    previous = plan.W//b
    total = 0
    for t in plan.runs:
        if type(t) is not tuple or len(t)!=3 or any(type(z) is not int for z in t):
            return False
        g,z,r = t
        if not (0<=g<=previous and g<=z<=plan.W//b and r>0):
            return False
        previous = g
        total += r
    return (total==plan.H//b+1 and not previous and
            plan.runs[-1][1]>=plan.runs[0][0] and plan.count>=n)


def _parameters(W,H,a,b):
    h = H//b
    q = W//b
    lam,s = b%a,W%a
    # The first edge sees all admissible vertical chains, including
    # their common unused remainder when the height has a mixed sum.
    x,y = floor_hull(lam,H%b%a,a,h)[1]
    slope = Fraction(y,x)
    l,k = slope.numerator,slope.denominator
    hull = floor_hull(-lam,s,a,q)  # upper boundary of -E(j)
    J = max(hull, key=lambda pt: l*pt[0]+k*pt[1])[0]
    return k,l,hull,J


def _supports(H,a,b):
    """Undominated height tests, from the initial slope to the boundary
    where the last low row class disappears.
    """
    D,lam = divmod(b,a)
    h,r = divmod(H,b)
    alpha,tail = divmod(r,a)
    hull = floor_hull(lam,tail,a,h)
    lower = max(Fraction(alpha-D+y,x+1) for x,y in hull)
    out = []
    for (x,y),(z,w) in zip(hull,hull[1:]):
        k,l = z-x,w-y
        stop = l < lower*k
        if stop:
            k,l = lower.denominator,lower.numerator
        g = y*k-x*l
        d = gcd(k,l)
        line = (g//d,l//d,k//d)
        if not out or out[-1]!=line:
            out.append(line)
        if stop:
            break
    return tuple(out)


def _planes(hull,h,m,alpha,D,lines,unit):
    """Lower envelope of rational planes for the correction above h*m."""
    yield -1,0,(m+D-1)//D,0
    for (x,y),(u,w) in zip(hull,hull[1:]):
        d,t = u-x,y-w
        c = -d*y-t*x
        if unit:
            k = lines[0][2]
            yield alpha*d, d-k*t, -h*c, d
            yield (alpha-D)*d-t, d-k*t, m*d-(h+1)*c, d
        else:
            for g,l,k in lines:
                yield (alpha*k+g)*d, l*d-k*t, -k*h*c, k*d
                yield (((alpha-D)*k+g)*d-t*k, l*d-k*t,
                       (m*d-(h+1)*c)*k, k*d)


def _reserve_high(h,J,reserve,u,hull,flat):
    if flat and u <= (h+1)*J:
        # All costs are linear up to J.  Fill in order with the endpoint
        # condition already accounted for.
        base = _join((*reserve[:-1], (0,reserve[-1][1]-1), (reserve[0][0],1)))
        spare = u-sum(x*n for x,n in base)
        runs = []
        for x,n in base:
            full = min(n,spare//(J-x)) if x<J else n
            spare -= full*(J-x)
            if full<n and spare:
                runs.extend(((J,full),(x+spare,1),(x,n-full-1)))
                spare = 0
            else:
                runs.extend(((J,full),(x,n-full)))
        return _join(runs)
    parts = _parts(hull,h+1,u)
    top,n = parts[-1]
    return _join(((top,n-1),*reversed(parts[:-1]),(top,1)))


def _make(W,H,a,b,flip,hull,J,U,v):
    h = H//b
    flat = v<=h*J and J*(b%a)<=W%a
    if not v:
        reserve = ((0,h+1),)
    elif flat:
        heights = tuple(reversed(_parts(floor_hull(b%a,H%b%a,a,h),J,v)))
        widths = _conjugate(heights)
        reserve = _join((*widths,(0,h+1-sum(n for _,n in widths))))
    else:
        reserve = _join((*reversed(_parts(hull,h,v)),(0,1)))
    high = _reserve_high(h,J,reserve,U+v,hull,flat)
    return BandPlan(W,H,a,b,tuple(_align(reserve,high)),flip)


def _round(hull,h,q,m,alpha,D,lines,value):
    """Test a fixed integer score with separate horizontal/vertical floors.

    The three coordinates are U, v and the integer correction Z for the horizontal count.
    Facets within each of the last two groups come from consecutive
    edges of the same convex line in one variable.
    """
    from lattice_strip import feasible
    rows = [[(1,0,0,-q)],[(0,1,0,0)],[(0,-1,0,h*q)],
            [(-1,-1,0,(h+1)*q)],[(-1,0,0,(m+D-1)//D)],
            [(g,l,-k,0) for g,l,k in lines]]
    low,high = [],[]
    for (x,y),(u,w) in zip(hull,hull[1:]):
        d,t = u-x,y-w
        c = -d*y-t*x
        low.append((alpha*d,-t,d,-h*c-d*value))
        high.append(((alpha-D)*d-t,-t,d,d*(m-value)-(h+1)*c))
    return feasible([*rows,low,high])


def _three_level(W,H,a,b,flip,hull):
    """The only nonflat low edge at height three when H = 3*b+alpha*a.

    Here floor(3*b/a)=3*D+2, 2*lam-a <= W%a < lam.  The proof removes
    low sums two and three except for the equal-width reserve below.
    """
    q,m,D = W//b,W//a,b//a
    candidates = []
    for v in (0,1,4,5,6):
        # Largest high sum u satisfying C_4(u) <= m+C_3(v).  Try also
        # the first integer beyond the crossing of the two capacities.
        budget = m+D*v+(v+1)//2
        u = 4*q
        for (x,y),(z,w) in zip(hull,hull[1:]):
            d,t = z-x,y-w
            u = min(u,(budget*d+4*(d*y+t*x))//(D*d+t))
        for j in (u,u+1):
            if q+v<=j<=4*q:
                candidates.append(_make(W,H,a,b,flip,hull,2,j-v,v))
    if q==4 and m<5*D+2:
        candidates.append(BandPlan(W,H,a,b,((1,2,3),(0,2,1)),flip))
    return max(candidates,key=lambda p:p.count)


def _bounds(W,H,a,b,flip=False,*,refine=True):
    h,t = divmod(H,b)
    q,m = W//b,W//a
    D,alpha = b//a,t//a
    k,l,hull,J = _parameters(W,H,a,b)
    if refine and h==3 and not t%a and q>=3 and k==3 and l==2 and J==2:
        plan = _three_level(W,H,a,b,flip,hull)
        return plan.count,plan
    limit = W*H//(a*b)-h*m
    lines = _supports(H,a,b)
    unit = l==1 and len(lines)==1
    planes = _planes(hull,h,m,alpha,D,lines,unit)
    if unit:
        # Replace v by k*floor(v/k) without decreasing the score.
        # Past h*J both marginal cost slopes are at least 1/k above D.
        top = min(h*q//k,(h*J+k-1)//k)
        val,U,z = maximize(planes,q,(h+1)*q,top,k,limit)
        v = k*z
    else:
        val,U,v = maximize(planes,q,(h+1)*q,h*q if J else 0,1,limit)

    def make(x,y):
        return _make(W,H,a,b,flip,hull,J,x,y)

    result = make(U,v)
    score = alpha*U+D*v+min((g*U+j*v)//d for g,j,d in lines)
    if score+result.vertical<h*m+val:
        # Joint rounding gains at most one over the two separate floors.
        hit = _round(hull,h,q,m,alpha,D,lines,val)
        if hit is None:
            val -= 1
        else:
            U,v,_ = hit
            result = max(result,make(U,v),key=lambda p:p.count)
    if result.count<h*m+val:
        if v>h*J:
            result = max(result,make(U,h*J),key=lambda p:p.count)
        if J and J*(b%a)<=W%a:
            # At the last point of the initial edge, a full reserve
            # column realizes the exact slope. Recheck both capacities.
            d = floor_hull(b%a,t%a,a,h)[1][0]
            if v>J*d:
                result = max(result,make(U,J*d),key=lambda p:p.count)
        result = max(result,make(U,0),key=lambda p:p.count)
    return h*m+val,result


def band_bounds(A,B,a,b):
    """Return (upper bound, feasible plan) using both choices of axes.

    All five original inputs are used by verify_bands. Here the count is
    omitted, and both walls may be shortened to their largest fitting sums.
    Return None for the cases handled directly by the single-orientation test.
    """
    W,H,a,b,_ = normalized(A,B,a,b,1)
    a,b = sorted((a,b))
    W,H = fitting_height(W,a,b), fitting_height(H,a,b)
    if a==b or min(W,H)<b:
        return None
    upper,plan = _bounds(W,H,a,b)
    if plan.count==upper or W==H:
        return upper,plan
    other,turned = _bounds(H,W,a,b,True)
    return min(upper,other),max(plan,turned,key=lambda p:p.count)
