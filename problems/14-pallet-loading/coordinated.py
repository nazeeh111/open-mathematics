"""Two simultaneous column decompositions for long pallet-loading strips.

All arithmetic, including selection of one step, is polynomial in the bit
length. Explicitly replaying every step is separate and has a size cap.
In the chosen frame a horizontal tile has width b, a vertical one width a.
"""
from dataclasses import dataclass
from math import gcd

from cyclic import Grid, footprint, normalized, verify_grids


@dataclass(frozen=True)
class Project:
    m: int
    w: int
    direction: int
    D: int
    F: int

    @property
    def product(self):
        return self.D*self.F

    def rows(self, length):
        return length*pow(self.w,-1,self.m) % self.m


def _project(W,H,m,w,*,tall=False):
    r,t = W%m,H%m
    s = 1 if r*t <= (m-r)*(m-t) else -1
    if tall and r+t==m and t<m-t:
        s=-1
    return Project(m,w,s,(-r%m if s<0 else r) if t else 0,s*t%m)


@dataclass(frozen=True)
class Run:
    """Columns of equal height and sign, starting at phase z.

    If the columns are primary, the phase moves by sign times width after
    each column. A return column starts its next column at the same phase.
    """
    count: int
    height: int
    sign: int
    z: int
    primary: bool


@dataclass(frozen=True)
class Pair:
    width: int
    horizontal: tuple
    vertical: tuple


@dataclass(frozen=True)
class Edge:
    """Row counts in the early and late groups."""
    early: int
    late: int
    phase: int


@dataclass(frozen=True)
class Cut:
    horizontal: Edge
    vertical: Edge

    def heights(self,a,b):
        h,v = self.horizontal,self.vertical
        return a*h.early+b*v.early,a*h.late+b*v.late


@dataclass(frozen=True)
class Gap:
    width: int
    height: int
    before: Cut
    after: Cut

    def demand(self,a,b):
        e,l = self.before.heights(a,b)
        f,r = self.after.heights(a,b)
        return max(e+l,f+r,l+f+self.height,e+r-self.height)


def _modified(H,a,b):
    return a>=4 and (3*a-4)*b+4<=H<min(a*b+2*(a-1)*(b-1),_row_height(a,b,H))


def _special(H,a,b,h,K):
    """A height-one primary may be internal to another column.

    In the two relevant congruence classes put those height-one
    pieces next to boundaries in both lists.
    """
    sign = h.direction
    mult,rem = divmod(b-sign,a)
    s,shift = divmod(H-(3*a-4)*b-3*sign,a)
    if rem or shift or not 1<=s<mult:
        return None
    lengths = (1,s*a+1,1) if sign>0 else (1,(mult-s)*a+1)
    ans = []
    if h.D:
        if sum(lengths)!=h.F:
            raise ArithmeticError("unequal primary heights")
        ans.append(Pair(h.D,(Run(1,h.F,sign,0,True),),
                        tuple(Run(1,d,-sign,-sign*h.D*j,True)
                              for j,d in enumerate(lengths))))
    e,t = divmod(K-h.product,b)
    if t or e<0 or e>b:
        raise ArithmeticError("invalid return width")
    if e:
        ans.append(Pair(e,(Run(1,b,1,h.D*sign,False),),
                        (Run(1,b,-1,-sign*h.D*len(lengths),True),)))
    return ans


def _columns(W,H,a,b):
    low = _modified(H,a,b)
    h,v = _project(W,H,b,a),_project(W,H,a,b,tall=low)
    K = footprint(W,H,a,b)
    if low:
        special = _special(H,a,b,h,K)
        if special is not None:
            yield from special
            return
    u = w = z = 0
    if h.product and v.product and h.F<a:
        g = gcd(h.F,v.F)
        u,w = v.F//g,h.F//g
        z = min(h.D//u,v.D//w)
    rh,rv = h.D-u*z,v.D-w*z
    G = a*max(0,(rh-a)//a)
    if G:
        yield Pair(G,(Run(1,h.F,h.direction,0,True),),
                   (Run(1,h.F,1,0,False),))
    if z:
        yield Pair(z,(Run(u,h.F,h.direction,h.direction*G,True),),
                   (Run(w,v.F,v.direction,0,True),))
    hs,vs = [],[]
    if rh>G:
        hs.append(Run(rh-G,h.F,h.direction,h.direction*(G+u*z),True))
    if rv:
        vs.append(Run(rv,v.F,v.direction,v.direction*w*z,True))
    extra,rem = divmod(K-h.product,b)
    left = K-v.product-G*h.F
    if rem or extra<0 or left<0 or left%a:
        raise ArithmeticError("incorrect remainder")
    if extra:
        hs.append(Run(extra,b,1,W,False))
    if left:
        vs.append(Run(1,left,1,W,False))
    if hs or vs:
        yield Pair(1,tuple(hs),tuple(vs))


def _progressions(runs):
    pos = 0
    for v in runs:
        end = pos+v.count*v.height
        yield pos,v.height,end
        pos = end


def _intersections(x,y,t):
    """Positive common ends up to t for two offset progressions."""
    r,h,u = x
    s,k,v = y
    g = gcd(h,k)
    if (r-s)%g:
        return 0
    per = h*(k//g)
    base = r+h*((s-r)//g*pow(h//g,-1,k//g)%(k//g))
    lo,hi = max(r,s),min(u,v,t)
    if hi<=lo:
        return 0
    return (hi-base)//per-(lo-base)//per


def _through(pair,t):
    xs,ys=tuple(_progressions(pair.horizontal)),tuple(_progressions(pair.vertical))
    n = sum(max(0,(min(u,t)-r)//h) for r,h,u in xs+ys)
    return n-sum(_intersections(x,y,t) for x in xs for y in ys)


def _length(pair):
    x,y = (sum(r.count*r.height for r in rs) for rs in (pair.horizontal,pair.vertical))
    if x!=y or x<=0:
        raise ArithmeticError("unequal column lists")
    return x


def _boundary(pair,number):
    if number==0:
        return 0
    # Search each progression by its index. Its numerical heights can
    # have many more bits than the number of columns.
    answer = _length(pair)
    for runs in (pair.horizontal,pair.vertical):
        for r,h,u in _progressions(runs):
            if _through(pair,u)>=number:
                index = _index(pair,number,r,h,u)
                answer = min(answer,r+h*index)
    return answer


def _index(pair,number,r,h,u):
    lo,hi = 1,min(number,(u-r)//h)
    while lo<hi:
        mid = (lo+hi)//2
        if _through(pair,r+h*mid)>=number:
            hi = mid
        else:
            lo = mid+1
    return lo


def _profile(p,H,c,runs,pos,d):
    """Both endpoint profiles of one column piece."""
    for t in runs:
        length = t.height*t.count
        if pos>=length:
            pos -= length
            continue
        j,y = divmod(pos,t.height)
        if y+d>t.height:
            raise ArithmeticError("step crosses a column end")
        s = t.sign
        z = t.z + (s*c*j if t.primary else 0)
        q = (z if s==1 else z-c) % p.m

        def edge(i):
            done,rest = p.rows(s*i),p.rows(H-s*i)
            return Edge(rest,done,q) if s==1 else Edge(done,rest,q)
        return edge(y),edge(y+d)
    raise ArithmeticError("step outside the column list")


def _step(W,H,a,b,pair,j):
    lo = _boundary(pair,j)
    hi = _boundary(pair,j+1)
    d,c = hi-lo,pair.width
    h0,h1 = _profile(_project(W,H,b,a),H,c,pair.horizontal,lo,d)
    v0,v1 = _profile(_project(W,H,a,b),H,c,pair.vertical,lo,d)
    return Gap(c,d,Cut(h0,v0),Cut(h1,v1))

def _meet(a,b,q,r):
    """Unique phase in [0,ab) that is q mod b and r mod a."""
    return q+b*((r-q)*pow(b,-1,a)%a)


def _free(out,a,b,x,y,w,h):
    if not w or not h:
        return
    if w<(a-1)*(b-1) or h%(a*b):
        raise ArithmeticError("incorrect free rectangle")
    j = w*pow(b,-1,a)%a
    i = (w-j*b)//a
    if i:
        out.append(Grid(x,y,a,b,i,h//b))
    if j:
        out.append(Grid(x+i*a,y,b,a,j,h//a))


def _realize(a,b,H,B,g):
    """One step between the anchors B and B+7ab.

    Bands in standard order are horizontal early/late, vertical early/late,
    free early/late, with empty bands retained.
    """
    c,d,p = g.width,g.height,a*b
    if not (0<c<=b and 0<d<=b):
        raise ValueError("gap cannot be made with these bands")
    h,v = g.before.horizontal.phase,g.before.vertical.phase
    if (h,v)!=(g.after.horizontal.phase,g.after.vertical.phase):
        raise ArithmeticError("inconsistent phases")
    phases = [h,(h+c)%b,v,(v+c)%a,None,None]
    types = [b,b,a,a,None,None]
    q0 = _meet(a,b,phases[1],v)
    q1 = _meet(a,b,h,v)
    split = H<g.demand(a,b)
    e,l = g.before.heights(a,b)
    f,k = g.after.heights(a,b)
    if split:
        plus = f+l+d==H+p
        if e+l!=H or f+k!=H or not (plus or e+k-d==H+p):
            raise ArithmeticError("invalid high bands")
        u = (a-1)*(b-1)
        if H<p+2*u:
            inv = pow(b,-1,a)

            def fills(h):
                return h>=b*(h*inv%a)

            for j in range(1,min(3,d)):
                u = e-d+j if plus else f+d-j
                if fills(u) and fills(H-p-u):
                    break
            else:
                raise ArithmeticError("no two-position split")
        lower,upper = u,H-p-u
        bottom = u if plus else u+p
        d1,d2 = e-bottom,u+(p if plus else 0)-f
        if min(d1,d2)<=0 or d1+d2!=d:
            raise ArithmeticError("incorrect split height")
        P = e
    else:
        P = max(e,f+d)

    def heights(cut,early):
        left,right = cut.horizontal,cut.vertical
        e,l = cut.heights(a,b)
        parts = [left.early*a,left.late*a,right.early*b,right.late*b,early-e,H-early-l]
        if min(parts)<0 or parts[4]%p or parts[5]%p:
            raise ArithmeticError("incorrect free height")
        return parts

    out=[]
    lengths = heights(g.before,P)
    order = [0,1,2,3,4,5]
    x = [B+(t or 0) for t in phases]

    def advance(i,end):
        y = sum(lengths[j] for j in order[:order.index(i)])
        z,w = lengths[i],end-x[i]
        if w<0:
            raise ArithmeticError("backwards run")
        if not z or not w:
            x[i] = end
            return
        if types[i] is None:
            _free(out,a,b,x[i],y,w,z)
        else:
            u = types[i]
            if w%u:
                raise ArithmeticError("off phase")
            out.append(Grid(x[i],y,u,p//u,w//u,z//(p//u)))
        x[i] = end

    def swap(i,j,at):
        ix=order.index(i)
        if order[ix+1]!=j:
            raise ArithmeticError("nonadjacent bands")
        advance(i,at)
        advance(j,at)
        order[ix:ix+2]=[j,i]

    swap(1,2,B+q0)
    if split:
        cut = B+2*p+q1
        for i in order:
            advance(i,cut+(0 if i in (0,2,4) else c))
        for y,z,left in ((0,lower,cut),(lower+p,upper,cut+c)):
            j=z*pow(b,-1,a)%a
            i=(z-j*b)//a
            if i<0:
                raise ArithmeticError("insufficient shelf height")
            if i:
                out.append(Grid(left,y,b,a,2*a,i))
            if j:
                out.append(Grid(left,y+i*a,a,b,2*b,j))
        _free(out,a,b,cut+c if plus else cut,lower,2*p-c if plus else 2*p+c,p)
        blanks=((cut,bottom,c,d1),(cut+2*p,f,c,d2))
        lengths = heights(g.after,f)
        x = [v+2*p for v in x]
    else:
        cut = B+3*p+q1
        # The late groups reach one cut together. Move the free group
        # around both without needing a second advance.
        swap(3,4,cut+c-2*p)
        swap(1,4,cut+c-2*p)
        for i in order:
            advance(i,cut+(0 if i in (0,2,4) else c))
        # The old late bands occupy [P,H) in the interval of width c.
        # The new early bands will occupy [0,P-d). The starts stay the same.
        lengths = heights(g.after,P-d)
        swap(4,1,cut+c+p)
        swap(4,3,cut+c+p)
        blanks=((cut,P-d,c,d),)
    swap(2,1,B+6*p+q0)
    if order!=list(range(6)):
        raise ArithmeticError("failed to restore standard order")
    for i in order:
        advance(i,B+7*p+(phases[i] or 0))
    return tuple(out),blanks


def _terminal(W,H,a,b,B):
    out=[]
    u = a*(H*pow(a,-1,b)%b)
    v = b*(H*pow(b,-1,a)%a)
    if u+v>H or W-B<a*b:
        raise ValueError("strip too short")
    if u:
        out.append(Grid(B+W%b,0,b,a,(W-B)//b,u//a))
    if v:
        out.append(Grid(B+W%a,u,a,b,(W-B)//a,v//b))
    _free(out,a,b,B,u+v,W-B,H-u-v)
    return tuple(out)

def _row_height(a,b,H):
    return a*(H*pow(a,-1,b)%b)+b*(H*pow(b,-1,a)%a)+2*a*b


def _schedule(W,H,a,b,steps):
    """Return (number of rows, steps per row, active height), or None."""
    p = a*b
    R = _row_height(a,b,H)
    cut = (3*a-4)*b+4 if a>=4 else p+2*(a-1)*(b-1)
    if H<min(R,cut):
        return None
    if W>=(7*steps+1)*p:
        return 1,steps,H
    capacity = 1+(H-R)//(5*p)
    if capacity<2 or steps<2:
        return None
    span = (steps+capacity-1)//capacity
    if W<(7*span+7)*p:
        return None
    return (steps+span-1)//span,span,R


def _join(t,i,rows,span,R):
    """Insert one complementary stack and cancel it with the preceding row.

    The first and last indices are the external ends of the layout.
    """
    a,b,W,H = t.a,t.b,t.W,t.H
    p = a*b
    B = 3*p
    end = B+7*span*p
    out = []
    if i==0:
        top = 5*(rows-1)*p+R
        out.extend(_terminal(B,R,a,b,0))
        _free(out,a,b,0,top,W,H-top)
        return tuple(out)
    if i==rows:
        start = B+7*(t.steps-(rows-1)*span)*p
        return tuple(Grid(z.x,z.y+5*(rows-1)*p,z.w,z.h,z.columns,z.rows)
                     for z in _terminal(W,R,a,b,start))

    # The state is read on entry to the next row. This includes
    # merging any excess coincident vertical groups after the first gap.
    y = 5*i*p
    g = t.gap(i*span)
    bands = []
    A = 0
    for m,e in ((b,g.before.horizontal),(a,g.before.vertical)):
        for r,q in ((e.early,e.phase),(e.late,(e.phase+g.width)%m)):
            if r:
                h = p//m*r
                bands.append((A,h,q,m))
                A += h
    d = len(bands)
    pad = (5-d)*p-R+A
    if d>3 or min(R-A,pad)<0:
        raise ArithmeticError("invalid intermediate state")
    _free(out,a,b,0,y-5*p+R,end,pad)
    _free(out,a,b,0,y+A,B,R-A)

    def run(x,y,w,h,m):
        if w:
            if w<0 or w%m or h%(p//m):
                raise ArithmeticError("invalid end phase")
            out.append(Grid(x,y,m,p//m,w//m,h//(p//m)))

    lo,hi = 0,end
    for j in reversed(range(d)):
        s,h,q,m = bands[j]
        left = (d-j)*p+q
        right = end+left
        low = y+s+h-(j+1)*p
        _free(out,a,b,lo,low,left-lo,(j+1)*p)
        _free(out,a,b,hi,y-5*p+s+h,right-hi,(4-j)*p)
        run(left,low,right-left,p-h,m)
        run(left,y+s,B+q-left,h,m)
        run(end+q,y-5*p+s,right-end-q,h,m)
        lo,hi = left,right
    _free(out,a,b,hi,y-5*p,W-hi,5*p)
    return tuple(out)


@dataclass(frozen=True)
class PairedStrip:
    W: int
    H: int
    a: int
    b: int
    flipped: bool

    @property
    def waste(self):
        return footprint(self.W,self.H,self.a,self.b)

    @property
    def count(self):
        return (self.W*self.H-self.waste)//(self.a*self.b)

    @property
    def pairs(self):
        return tuple(_columns(self.W,self.H,self.a,self.b))

    @property
    def steps(self):
        return sum(_through(t,_length(t)) for t in self.pairs)

    @property
    def schedule(self):
        plan = _schedule(self.W,self.H,self.a,self.b,self.steps)
        if plan is None:
            raise ValueError("no row schedule")
        return plan

    @property
    def blocks(self):
        rows = self.schedule[0]
        return self.steps+(1 if rows==1 else rows+1)

    def gap(self,j):
        if type(j) is not int or j<0:
            raise IndexError("expected a nonnegative step")
        for t in self.pairs:
            size = _through(t,_length(t))
            if j<size:
                return _step(self.W,self.H,self.a,self.b,t,j)
            j -= size
        raise IndexError("step out of range")

    def block(self,j):
        """Grid runs and zero, one or two gaps, in the input axes, in normalized units.

        Step indices precede the terminal grids or the row joins.
        """
        if type(j) is not int or j<0 or j>=self.blocks:
            raise IndexError("block out of range")
        a,b = self.a,self.b
        rows,span,R = self.schedule
        p = a*b
        if j<self.steps:
            i,k = divmod(j,span)
            B = (7*k+(3 if rows>1 else 0))*p
            boxes,blanks = _realize(a,b,R,B,self.gap(j))
            if i:
                boxes = tuple(Grid(z.x,z.y+i*5*p,z.w,z.h,z.columns,z.rows) for z in boxes)
                blanks = tuple((x,y+i*5*p,w,h) for x,y,w,h in blanks)
        elif rows==1:
            boxes,blanks = _terminal(self.W,R,a,b,7*p*span),()
        else:
            boxes,blanks = _join(self,j-self.steps,rows,span,R),()
        if self.flipped:
            boxes = tuple(Grid(z.y,z.x,z.h,z.w,z.rows,z.columns) for z in boxes)
            blanks = tuple((y,x,h,w) for x,y,w,h in blanks)
        return boxes,blanks


def _plans(A,B,u,v):
    w,h,u,v,_ = normalized(A,B,u,v,1)
    a,b = sorted((u,v))
    if not 1<a<b:
        return
    # The shorter width can require fewer steps, even no steps.
    for flip in (w<h,w>=h):
        W,H = (h,w) if flip else (w,h)
        t = PairedStrip(W,H,a,b,flip)
        if _schedule(W,H,a,b,t.steps) is not None:
            yield t


def paired_strip(A,B,u,v):
    """Try both orientations, using the longer width first."""
    return next(_plans(A,B,u,v),None)


def verify_paired(A,B,u,v,n,certificate):
    """Bind every field to the original input, with no loop over the gaps."""
    normalized(A,B,u,v,n)
    t = certificate
    if (type(t) is not PairedStrip or type(t.flipped) is not bool or
        not all(type(x) is int for x in (t.W,t.H,t.a,t.b))):
        return False
    return t in _plans(A,B,u,v) and t.count>=n


def reconstruct(A,B,u,v,*,limit=120):
    """Expand at most limit steps and check the resulting grid list."""
    t = paired_strip(A,B,u,v)
    if t is None:
        raise ValueError("outside the sufficient conditions")
    if type(limit) is not int or limit<0 or t.steps>limit:
        raise ValueError("explicit replay exceeds the step limit")
    out = []
    gaps = []
    for j in range(t.blocks):
        boxes,blanks = t.block(j)
        out.extend(boxes)
        gaps.extend(blanks)
    if (sum(g.columns*g.rows for g in out)!=t.count or
        sum(w*h for x,y,w,h in gaps)!=t.waste or
        not verify_grids(A,B,u,v,t.count,out)):
        raise ArithmeticError("original grid verification failed")
    return tuple(out),tuple(gaps)
