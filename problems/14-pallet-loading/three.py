"""Optimal strips below three long sides and two families of taller strips.

All public packing routines take the original dimensions. Grid coordinates
and the parameters inside a plan use gcd-normalized units. The finder may
shorten both walls to fitting sums. The verifiers only require containment.
"""
from dataclasses import dataclass
from fractions import Fraction

from cyclic import Grid, normalized, verify_grids
from period import fitting_height
from strip import strip_grids


def _upper(points):
    """Upper hull: drop collinear interior points and rightward upturns."""
    out = []
    for x,y in sorted(set(points)):
        while len(out)>=2:
            i,j = out[-2]
            k,l = out[-1]
            if (l-j)*(x-k)>(y-l)*(k-i):
                break
            out.pop()
        out.append((x,y))
    return out


def floor_hull(p, t, n, U):
    """Upper hull of (i, floor((p*i+t)/n)), for integers 0 <= i <= U.

    The Euclidean recursion is iterative to allow very large bit lengths.
    """
    if U<0 or n<=0:
        raise ValueError("invalid floor domain")
    stack = []
    while True:
        slope,p = divmod(p,n)
        intercept,t = divmod(t,n)
        Y = (p*U+t)//n
        stack.append((U,Y,slope,intercept))
        if not Y:
            break
        p,t,n,U = n,t-n*Y,p,Y-1
    hull = []
    while stack:
        U,Y,slope,intercept = stack.pop()
        points = [(0,0),(U,Y)]+[(-y,Y-x) for x,y in hull]
        hull = [(x,y+slope*x+intercept) for x,y in _upper(points)]
    return tuple(hull)


def _parts(hull, k, h):
    """Return sorted pairs (part, multiplicity) on one upper-hull edge."""
    if k<=0 or h<0 or h>k*hull[-1][0]:
        raise ValueError("infeasible sum")
    left = 0
    for right,_ in hull:
        if k*right==h:
            return ((right,k),)
        if k*right>h:
            copies,extra = divmod(h-k*left,right-left)
            runs = ((left,k-copies-bool(extra)),(left+extra,int(bool(extra))),
                    (right,copies))
            return tuple((i,n) for i,n in runs if n)
        left = right
    raise ArithmeticError("missing edge")


def _parameters(W, H, a, b, T):
    q,D,alpha = W//b,b//a,(H-b)//a
    M = min(q,T,max(0,(D+1)*T-alpha))
    L = T-M
    R = min(D*M,alpha-L*(D+1))
    return q,D,alpha,M,L,R


def _flip(z):
    return Grid(z.y,z.x,z.h,z.w,z.rows,z.columns)


@dataclass(frozen=True)
class OneBand:
    W: int
    H: int
    a: int
    b: int
    T: int
    parts: tuple
    transpose: bool = False

    @property
    def count(self):
        q,_,alpha,_,_,R = _parameters(self.W,self.H,self.a,self.b,self.T)
        r = self.W%self.b
        return q*alpha+R+sum(n*((j*self.b+r)//self.a) for j,n in self.parts)

    @property
    def slots(self):
        return 3*self.T+2

    def _prefix(self, k):
        ans = 0
        for j,n in self.parts:
            take = min(n,k)
            ans += take*j
            k -= take
        return ans

    def grid_at(self, index):
        """Slot 0 is the unused band. For group i the three slots starting
        at 3*i+1 are left, right and vertical. The final slot is vertical.
        Empty slots return None. All returned positions use the input axes.
        """
        if type(index) is not int or not 0<=index<self.slots:
            raise IndexError(index)
        W,H,a,b,T = self.W,self.H,self.a,self.b,self.T
        q,D,alpha,M,L,R = _parameters(W,H,a,b,T)
        used = L*(D+1)+R
        if not index:
            grid = Grid(0,0,b,a,q,alpha-used)
        else:
            i,kind = divmod(index-1,3)

            def rows(k):
                return min(k,L)*(D+1)+min(max(0,k-L)*D,R)

            prev = b*(self._prefix(i)+max(0,i-L))
            y = a*(alpha-rows(i))
            if i==T:
                grid = Grid(prev,y,a,b,(W-prev)//a,1)
            else:
                j = self._prefix(i+1)-self._prefix(i)
                z = prev+(j+(i>=L))*b
                u = prev+j*b+W%b
                height = rows(i+1)-rows(i)
                if kind==0:
                    grid = Grid(0,y-height*a,b,a,z//b,height)
                elif kind==1:
                    grid = Grid(u,y-height*a+b,b,a,(W-u)//b,height)
                else:
                    grid = Grid(prev,y,a,b,(u-prev)//a,1)
        if not grid.columns or not grid.rows:
            return None
        return _flip(grid) if self.transpose else grid


def verify_one_band(A,B,a,b,n,plan):
    """Check the compressed witness without optimizing or enumerating slots."""
    W,H,a,b,_ = normalized(A,B,a,b,n)
    a,b = sorted((a,b))
    if (type(plan) is not OneBand or type(plan.transpose) is not bool
            or not all(type(z) is int for z in (plan.a,plan.b,plan.W,plan.H,plan.T))
            or (plan.a,plan.b)!=(a,b) or type(plan.parts) is not tuple
            or not 1<=len(plan.parts)<=3):
        return False
    if plan.transpose:
        W,H = H,W
    T = plan.T
    if not (T>=0 and 0<plan.W<=W and b<=plan.H<=H and (plan.H-b)%a==0):
        return False
    q,D,alpha,M,L,R = _parameters(plan.W,plan.H,a,b,T)
    if R<0 or L*(D+1)+R>alpha:
        return False
    total = number = 0
    for pair in plan.parts:
        if type(pair) is not tuple or len(pair)!=2:
            return False
        j,k = pair
        if type(j) is not int or type(k) is not int or not 0<=j<=q or k<=0:
            return False
        number += k
        total += j*k
    return number==T+1 and total==q-M and plan.count>=n


def _one_band(W,H,a,b,flip):
    """Optimize directly. Only affine breakpoints and hull vertices matter."""
    alpha = (H-b)//a
    q,r = divmod(W,b)
    D = b//a
    g = alpha*a//b
    maximum = min((alpha+D-1)//D,q+g)
    hull = floor_hull(b,r,a,q)
    candidates = {g,maximum}

    def add(num,den):
        if den:
            i = num//den
            candidates.update((i,i+1))

    add(alpha,D+1)
    add(alpha,D)
    add(q+alpha,D+1)
    add(q,1)
    for x,_ in hull:
        # Solve q-M = (T+1)*x under each of the four affine rules for M.
        for slope,offset in ((0,0),(1,0),(D+1,-alpha),(0,q)):
            add(q-offset-x,slope+x)

    def plan(T):
        M = _parameters(W,H,a,b,T)[3]
        return OneBand(W,H,a,b,T,_parts(hull,T+1,q-M),flip)

    return max((plan(T) for T in sorted(candidates) if g<=T<=maximum),
               key=lambda p:p.count)


def _total(grids):
    return sum(z.columns*z.rows for z in grids)


def _positive(grids):
    return tuple(z for z in grids if z.columns and z.rows)


def _best(choices):
    return max((_positive(g) for g in choices),key=_total)

def many_domain(H,a,b):
    """Check the two possible floor laws through their extreme parities."""
    h,t = divmod(H,b)
    if h<1 or t%a:
        return False
    lam = b%a
    if h*lam<a:
        return True
    e = 2*lam-a
    return (e>=0 and (h-1+h%2)*e<a and (h-h%2)*e<2*a)


@dataclass(frozen=True)
class ManyBands:
    """Runs are pairs (horizontal columns in one layer, layer count)."""
    W: int
    H: int
    a: int
    b: int
    w: int
    runs: tuple
    transpose: bool = False

    def _layers(self):
        i = 0
        for u,k in self.runs:
            n = min(k,max(0,2*self.w-i))
            for length,skip in ((n,self.b),(k-n,0)):
                if length:
                    width = self.W-skip
                    yield i,length,u,skip,width//self.a,(width-u*self.b)//self.a
                    i += length

    @property
    def vertical(self):
        m,h,D = self.W//self.a,self.H//self.b,self.b//self.a
        return min(h*m-2*self.w*D,sum(k*f for _,k,_,_,_,f in self._layers()))

    @property
    def count(self):
        alpha = (self.H%self.b)//self.a
        return (self.w*(2*(self.b//self.a)+1)+self.vertical
                +alpha*sum(u*k for u,k in self.runs))

    @property
    def slots(self):
        return 1+3*(self.H//self.b+1)

    def _layer_at(self,i):
        # Collapse an interval of equal vertical capacities. Offsets refer
        # to active, nonempty rows, independent of the physical tile count.
        left = previous = 0
        remaining = self.vertical
        for start,k,u,skip,m,f in self._layers():
            full = min(k,remaining//f) if f else k
            rest = remaining-full*f
            single = int(rest>0 and full<k)
            at = start
            for length,y in ((full,f),(single,rest),(k-full-single,0)):
                if length:
                    first = max(0,left+y-previous)
                    if i<at+length:
                        count = max(0,first+(i-at)*(y-m))
                        return u,skip,count,y-count
                    left = max(0,first+(length-1)*(y-m))
                    previous = m
                    at += length
                    remaining -= length*y
        raise IndexError(i)

    def grid_at(self,index):
        """Slot 0 is the reserve. The next three per layer, bottom to top,
        give the left, horizontal and right grids. Empty grids return None.
        """
        if type(index) is not int or not 0<=index<self.slots:
            raise IndexError(index)
        a,b,W,t = self.a,self.b,self.W,self.H%self.b
        if not index:
            g = Grid(0,0,b,a,1,self.w*(2*(b//a)+1))
        else:
            i,part = divmod(index-1,3)
            u,skip,left,right = self._layer_at(i)
            if part==0:
                g = Grid(skip,i*b,a,b,left,1)
            elif part==1:
                g = Grid(skip+left*a,i*b,b,a,u,t//a)
            else:
                g = Grid(W-right*a,(i-1)*b+t,a,b,right,1)
        if not g.rows or not g.columns:
            return None
        return _flip(g) if self.transpose else g


def verify_many(A,B,a,b,n,plan):
    """Check the run data and its capacities, independently of optimality."""
    W,H,a,b,_ = normalized(A,B,a,b,n)
    a,b = sorted((a,b))
    if (type(plan) is not ManyBands or type(plan.transpose) is not bool or
            not all(type(z) is int for z in (plan.a,plan.b,plan.W,plan.H,plan.w))
            or (plan.a,plan.b)!=(a,b) or type(plan.runs) is not tuple
            or not 1<=len(plan.runs)<=8):
        return False
    if plan.transpose:
        W,H = H,W
    if not (b<=plan.H<=H and b<=plan.W<=W and (plan.H%b)%a==0):
        return False
    h = plan.H//b
    if not 0<=2*plan.w<=h:
        return False
    if plan.w and (2*(b%a)<a or plan.W%a<b%a):
        return False
    i = 0
    for pair in plan.runs:
        if type(pair) is not tuple or len(pair)!=2:
            return False
        u,k = pair
        if (type(u) is not int or type(k) is not int or k<=0
                or not 0<=u<=plan.W//b-int(i<2*plan.w)):
            return False
        i += k
    return i==h+1 and (not plan.w or plan.runs[-1][0]>=1) and plan.count>=n


def _segments(hulls):
    """Merge the hulls in order of decreasing marginal vertical capacity."""
    edges = []
    for group,hull in enumerate(hulls):
        for (x,y),(u,v) in zip(hull,hull[1:]):
            edges.append((Fraction(v-y,u-x),group,x,u))
    return sorted(edges,key=lambda z:z[0],reverse=True)


def _allocate(h,q,w,J,hulls,edges):
    sizes = (h-2*w,2*w+1) if w else (h+1,0)
    units = [0,0]
    for _,group,x,y in edges:
        t = min(J,(y-x)*sizes[group])
        units[group] += t
        J -= t
    if J:
        raise ArithmeticError("infeasible part sum")
    if not w:
        return tuple((q-j,n) for j,n in _parts(hulls[0],h+1,units[0]))
    # Assign restricted parts to the first 2w layers and the last layer.
    runs = list(_parts(hulls[1],sizes[1],units[1]))
    last,k = runs.pop()
    if k>1:
        runs.append((last,k-1))
    out = [(q-1-j,n) for j,n in runs]
    if sizes[0]:
        out.extend((q-j,n) for j,n in _parts(hulls[0],sizes[0],units[0]))
    out.append((q-last,1))
    return tuple(out)


def _reserved_optimum(q,h,D,m,alpha,hulls,edges):
    """Maximize w+alpha*U with all intervening spaces filled.

    U is bounded by the lower envelope of rational lines; on a single
    interval, optimize its integer floor by the same hull algorithm.
    """
    bounds = [(-2,(h+1)*q,1)]
    # At the current slope take either endpoint of a maximizing face.
    # Track these vertices incrementally, without a scan per edge.
    x = [0,0]
    for slope,group,start,end in edges:
        n,d = slope.numerator,slope.denominator
        intercept = [d*H[i][1]-n*H[i][0] for H,i in zip(hulls,x)]
        f,g = intercept
        bounds.append((-2*n+2*(g-f)+2*D*d,
                       n*(h+1)*q+h*f+g-d*h*m,n))
        x[group] += 1
    best = None
    for A,B,C in bounds:
        lo,hi = 1,h//2
        for a,b,c in bounds:
            coef,rhs = A*c-a*C,b*C-B*c
            if coef>0:
                hi = min(hi,rhs//coef)
            elif coef<0:
                lo = max(lo,-((-rhs)//coef))
            elif rhs<0:
                hi = 0
                break
        if lo>hi:
            continue
        for i,U in floor_hull(A,B+A*lo,C,hi-lo):
            w = lo+i
            key = w+alpha*U,w,U
            if best is None or key>best:
                best = key
    if best is None:
        raise ArithmeticError("empty reserve envelope")
    return best[1:]


def _many_bands(W,H,a,b,flip):
    h,t = divmod(H,b)
    q,r = divmod(W,b)
    m,s = divmod(W,a)
    D,lam = divmod(b,a)
    alpha = t//a
    hulls = floor_hull(b,r,a,q),floor_hull(b,r,a,q-1)
    edges = _segments(hulls)

    def make(w,J):
        runs = _allocate(h,q,w,J,hulls,edges)
        return ManyBands(W,H,a,b,w,runs,flip)

    # With no reserve, check hull corners and the crossing of the cap.
    candidates = {(h+1)*x for x,_ in hulls[0]}
    for (x,y),(u,v) in zip(hulls[0],hulls[0][1:]):
        if (h+1)*y<=h*m<=(h+1)*v:
            J = x*(h+1)+(h*m-(h+1)*y)*(u-x)//(v-y)
            candidates.add(J)
            if J<q*(h+1):
                candidates.add(J+1)
    plans = [make(0,J) for J in sorted(candidates)]
    if h>=2 and 2*lam>=a and s>=lam:
        w,U = _reserved_optimum(q,h,D,m,alpha,hulls,edges)
        plans.append(make(w,(h+1)*q-2*w-U))
    return max(plans,key=lambda p:p.count)


def _no_band(W,H,a,b):
    D,lam = divmod(b,a)
    if 2*lam>a:
        return tuple(strip_grids(W,H,a,b))
    alpha = H//a
    K = alpha-2*D-1
    q,r = divmod(W,b)
    m0,rho = divmod(r,a)
    if rho+lam<a:
        x = (q-1)*b
        return _best(([Grid(0,0,b,a,q,alpha),Grid(q*b,0,a,b,m0,2)],
                      [Grid(0,0,b,a,q-1,alpha),Grid(x,0,a,b,m0,2),
                       Grid(W-m0*a,H-b,a,b,m0,1),Grid(x,H-K*a,b,a,1,K),
                       Grid(W-b,0,b,a,1,D+K)]))
    first = [Grid(0,0,b,a,q-1,alpha),Grid((q-1)*b,0,a,b,D+m0+1,2),
             Grid((q-1)*b,2*b,b,a,1,K)]
    second = [Grid(0,0,b,a,q-2,alpha)]
    widths = ((m0+1)*a,D*a,b)*2
    heights = (b,b,K*a)*2
    for i in range(3):
        for j in range(3):
            z = i+j
            x = (q-2)*b+sum(widths[j:z])
            y = sum(heights[i:z])
            w,h = (b,a) if z%3==2 else (a,b)
            second.append(Grid(x,y,w,h,widths[z]//w,heights[z]//h))
    return _best((first,second))


def _unit(W,H,b):
    q,r = divmod(W,b)
    h,t = divmod(H,b)
    direct = [Grid(0,0,b,1,q,H),Grid(q*b,0,1,b,r,h)]
    arms = [Grid(0,0,b,1,1,t),Grid(b,0,1,b,W-b,1),
            Grid(r,b,b,1,q,H-b),Grid(0,t,1,b,r,h)]
    return _best((direct,arms))


def optimal_strip(A,B,a,b):
    """Return a tuple of grids or a OneBand. None means off domain."""
    W,H,a,b,_ = normalized(A,B,a,b,1)
    a,b = sorted((a,b))
    W,H = fitting_height(W,a,b),fitting_height(H,a,b)
    flip = W<H
    if flip:
        W,H = H,W
    if not H:
        return ()
    if a==b:
        return (Grid(0,0,1,1,H,W) if flip else Grid(0,0,1,1,W,H),)
    if H<2*b:
        boxes = strip_grids(W,H,a,b)
    elif a==1:
        boxes = _unit(W,H,b)
    elif (H-b)%a==0 and (H//b-1)*(a-b%a)<a:
        return _one_band(W,H,a,b,flip)
    elif many_domain(H,a,b):
        return _many_bands(W,H,a,b,flip)
    elif H>=3*b:
        return None
    elif H%a==0:
        boxes = _no_band(W,H,a,b)
    else:
        raise ArithmeticError("missing filling sum")
    return tuple(map(_flip,boxes)) if flip else tuple(boxes)


def verify_strip(A,B,a,b,n,plan):
    if type(plan) is OneBand:
        return verify_one_band(A,B,a,b,n,plan)
    if type(plan) is ManyBands:
        return verify_many(A,B,a,b,n,plan)
    return type(plan) is tuple and verify_grids(A,B,a,b,n,plan)


def optimum(plan):
    return _total(plan) if type(plan) is tuple else plan.count
