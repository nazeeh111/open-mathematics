"""Exact optimization when the normalized shorter tile side is three.

The floor formulas in _upper apply after the shorter strips handled in
the earlier paper. Every construction returns explicit grid boxes.
The largest loops in the new constructions concern at most eight long
sides or three groups. All loops are independent of the number of individual tiles.
"""
from itertools import product

from cyclic import Grid, normalized, verify_grids
from farey import BandPlan
from integer_height import integer_height
from one_three import one_three
from three import ManyBands, _flip, _one_band, optimal_strip, optimum


def _placed(boxes, x, y, flip=False):
    for g in boxes:
        if flip:
            g = _flip(g)
        if g.columns and g.rows:
            yield Grid(x+g.x, y+g.y, g.w, g.h, g.columns, g.rows)


def _plain(blocks):
    """Uniform subgrids, omitting empty pieces."""
    return tuple(Grid(x,y,w,h,c,r) for x,y,w,h,c,r in blocks if c and r)


def _materialize(plan):
    if type(plan) is tuple:
        return plan
    if plan.slots > 24:
        raise ArithmeticError("unbounded auxiliary layout")
    return tuple(t for i in range(plan.slots) if (t := plan.grid_at(i)))


def _fill(b, m, y):
    """Perfectly tile m*b by y, where m is a multiple of three."""
    if not m:
        return ()
    j = b*y % 3
    if m % 3 or y < j*b:
        raise ValueError("invalid full strip")
    return _plain(((0,0,3,b,m*b//3,j), (0,j*b,b,3,m,(y-j*b)//3)))


def _arm_loss(b, m, y):
    """Waste in units of b in a rectangle of size (m*b) by y."""
    if y < (b*y % 3)*b:
        return m*(y%3)
    if (b % 3 == 1 and m % 3 == y % 3 == 2 and
            (m == 2 or y < 3*b-1)):
        return 4
    return m*y % 3


def _arm(b, m, y):
    if not m or not y:
        return ()
    if y < (b*y % 3)*b:
        return _plain(((0,0,b,3,m,y//3),))
    k = m % 3
    if k == y % 3 == 2 and b % 3 == 2:
        part = _plain(((0,0,3,b,2*b//3,1),(0,b,b,3,2,(y-b)//3)))
    elif k == y % 3 == 2 and m >= 5 and y >= 3*b-1:
        k = 5
        plan = ManyBands(5*b,3*b-1,3,b,0,((2,3),))
        part = _materialize(plan) + _plain(((0,3*b-1,b,3,k,(y-3*b+1)//3),))
    else:
        part = _plain(((0,0,b,3,k,y//3),))
    return part + tuple(_placed(_fill(b,m-k,y),k*b,0))


def _frame(W, H, b, target, negative):
    q,r = divmod(W,b)
    h,t = divmod(H,b)
    Q,S = q+negative,h+negative
    R,T = r-negative*b,t-negative*b
    for i in range(negative,Q-negative+1):
        I = Q-i
        for j in range(negative,S-negative+1):
            J = S-j
            arms = ((i,j*b+T,0,0,False),
                    (j,I*b+R,i*b,0,True),
                    (I,J*b+T,i*b+R,j*b,False),
                    (J,i*b+R,0,j*b+T,True))
            loss = R*T + b*sum(_arm_loss(b,m,y) for m,y,_,_,_ in arms)
            if W*H-loss == 3*b*target:
                return tuple(g for m,y,x,z,flip in arms
                             for g in _placed(_arm(b,m,y),x,z,flip))
    return None


class _Cross:
    """Left edges of the current stack of horizontal and vertical groups."""
    def __init__(self, b, rows, bands=(1,1)):
        self.b = b
        self.g = len(rows)
        self.order = list(range(self.g+len(bands)))
        self.heights = [3*r for r in rows] + [b*k for k in bands]
        self.start = [0]*len(self.order)
        self.boxes = []
        if any(h <= 0 for h in self.heights):
            raise ValueError("empty group")

    def _finish(self, i, x, terminal=False):
        b = self.b
        w,h = (b,3) if i < self.g else (3,b)
        left = self.start[i]
        j = self.order.index(i)
        y = sum(self.heights[t] for t in self.order[:j])
        cols,rem = divmod(x-left,w)
        if cols < 0 or (rem and not terminal):
            raise ArithmeticError("inconsistent crossing")
        if cols:
            self.boxes.append(Grid(left,y,w,h,cols,self.heights[i]//h))

    def swap(self, group, band, x, delta):
        """Exchange adjacent horizontal and vertical groups."""
        bands = (band,) if isinstance(band,int) else band
        other = tuple(self.g+k for k in bands)
        i = self.order.index(group[0])
        j = self.order.index(other[0])
        u,v = len(group),len(other)
        if (tuple(self.order[i:i+u]) != group or
                tuple(self.order[j:j+v]) != other or j not in (i-v,i+u)):
            raise ArithmeticError("invalid neighbors")
        h = sum(self.heights[k] for k in group)
        if delta*(h-sum(self.heights[k] for k in other)) < 0:
            raise ArithmeticError("invalid shift")
        for k in group:
            self._finish(k,x)
        for k in other:
            self._finish(k,x+delta)
        lo = min(i,j)
        self.order[lo:lo+u+v] = other+group if i < j else group+other
        for k in group:
            self.start[k] = x+delta
        for k in other:
            self.start[k] = x

    def end(self, W):
        for i in self.order:
            self._finish(i,W,True)
        return tuple(self.boxes)


def _plus(W, H, b):
    """Three full lengths and two vertical bands, plus sign."""
    q,r = divmod(W,b)
    t,l,s = H%b,b%3,W%3
    N = (H-2*b)//3
    if not r:
        return _arm(b,q,H)
    if r == s == 1:
        if t == 3-l:
            return _plain(((0,0,3,b,W//3,2),(0,2*b,b,3,q,N)))
        # For q=3 the shorter height has t <= r by sorting.
        D = b//3
        z = _Cross(b,(1,D,1))
        x = (3-l)*b
        z.swap((1,2),0,x,1)
        z.swap((0,),0,x,0)
        z.swap((1,2),1,x+1,0)
        z.swap((1,),1,3*b+1,-1)
        z.swap((0,1),0,(3+l)*b,1)
        return z.end(W)+_plain(((0,3*b+6-l,b,3,q,(t-6+l)//3),))

    u = (-s)%3
    if q == 3:  # Both walls require two long sides.
        u = 0
    if u > r:
        raise ArithmeticError("invalid positive allocation")
    i = -l*u % 3
    j = i+(-l*r-i)%3
    z = _Cross(b,(N,))
    z.swap((0,),0,i*b,u)
    z.swap((0,),1,j*b+u,r-u)
    return z.end(W)


def _least(k, value, b):
    """Smallest i >= k with i*b congruent to value modulo 3."""
    return k+(b*value-k)%3


def _negative(W, H, b, target):
    """At most three groups crossing two bands, with gaps."""
    q,r = divmod(W,b)
    c = b-r
    h = H//b
    D = b//3
    N = (H-2*b)//3
    g = h-1
    if N > g*D:
        # A double band moves across 2D+1 rows at once.
        i = _least(1,c,b)
        if g == 2:
            keep = W-b if (W-c)%3 == 2 else W
            z = _Cross(b,(N,),(2,))
            z.swap((0,),0,i*b,-c)
            col = _plain(((keep,0,b,3,(W-keep)//b,H//3),))
            return z.end(keep)+col
        for d in range(min(2,c)+1):
            j = _least(i+int(d>0),c+d,b)
            k = _least(max(j,i+1),2*c,b)
            if max(j*b,k*b-d) > W:
                continue
            z = _Cross(b,(D,2*D+1))
            # Initially the top group crosses both bands as a unit.
            z.swap((1,),(0,1),i*b,-c)
            z.swap((0,),0,j*b,-d)
            z.swap((0,),1,k*b-d,d-c)
            boxes = z.end(W)
            if optimum(boxes) == target:
                return boxes
        return None

    options = sorted({0,c,*range(1,min(c,3)+1)})
    for us in product(options,repeat=g):
        first = last = total = prev = 0
        pairs = []
        for k,u in enumerate(us,1):
            i = _least(first+int(u>0),total+u,b)
            j = _least(max(i,last+int(prev<c)),k*c-total,b)
            if max(i*b,j*b-u)>W:
                break
            pairs.append((i,j))
            first,last,total,prev = i,j,total+u,u
        if len(pairs)<g:
            continue
        z = _Cross(b,(N-(g-1)*D,)+(D,)*(g-1))
        for k,(i,j) in enumerate(pairs):
            u = us[k]
            z.swap((g-1-k,),0,i*b,-u)
            z.swap((g-1-k,),1,j*b-u,u-c)
        boxes = z.end(W)
        if optimum(boxes) == target:
            return boxes
    return None


def _small_positive(W, H, b):
    """Transpose the five boxes and then append the missing strips."""
    q,r = divmod(W,b)
    t = H%b
    m,n = (2*b-2)//3,(2*b+1)//3
    seed = (Grid(0,0,b,3,4,1), Grid(0,3,b,3,2,m),
            Grid(2*b,3,3,b,n,1), Grid(2*b+1,b+3,b,3,2,m),
            Grid(0,2*b+1,3,b,n,1))
    w,h = q*b+1,4*b+1
    return (tuple(map(_flip,seed))
            + tuple(_placed(_fill(b,q-3,h),3*b+1,0))
            + _plain(((w,0,3,b,(r-1)//3,4),(0,h,b,3,q,(t-1)//3))))


def _upper(W, H, b):
    """After the earlier strips. W >= H and both at least 3b."""
    q,r = divmod(W,b)
    h,t = divmod(H,b)
    c,e,l = b-r,b-t,b%3
    upper = (W*H-min(r*t,c*e))//(3*b)
    if h == 3:
        # The coefficient of b in the short filling is two, and the
        # longer filling has that same coefficient if q is also three.
        fail = (q==3 and r+t<b) or (q%3==0 and r==1 and t==3-l)
        return upper-int(fail)
    if h == 4:
        if q in (4,5) and c%3==e%3==0:
            excess = l if q == 4 else 0
            return upper-int(b-c-e>excess)
        if l==2 and q%3==1:
            if (c==1 and (e==3 or (q==4 and e%3==0))) or (
                    q==4 and e==1 and c%3==0):
                return upper-1
    return upper


def _central(W, H, b, target):
    """Both wall quotients bounded by eight. Return a constant-size grid list."""
    if max(W,H) >= 9*b:
        raise ValueError("expected the reduced board")
    q,r = divmod(W,b)
    h,t = divmod(H,b)
    for neg in (0,1):
        boxes = _frame(W,H,b,target,neg)
        if boxes is not None:
            return boxes
    if h==3:
        if r+t<b:
            return _plus(W,H,b)
        return _negative(W,H,b,target)
    if h==4:
        if q==4 and b%3==1 and r%3==t%3==1:
            return _materialize(BandPlan(W,H,3,b,((2,2,2),(0,2,1),(0,1,1),(0,2,1))))
        if r+t<=b and b%3==1 and q%3==0 and r%3==t%3==1:
            return _small_positive(W,H,b)
        if (b-t)%3==0:
            boxes = _negative(W,H,b,target)
            if boxes is not None:
                return boxes
        if q==4 and (b-r)%3==0:
            boxes = _negative(H,W,b,target)
            if boxes is not None:
                return tuple(map(_flip,boxes))
    raise ArithmeticError("missing central layout")


def _reduced(W,H,b):
    q,r = divmod(W,b)
    h,t = divmod(H,b)
    if h<3 or q<h or (h==3 and ((H-2*b)%3 or (q==3 and (W-2*b)%3))):
        raise ValueError("outside the new cases")

    def shorten(k):
        base = 5 if h>=5 else 6
        return base+(k-base)%3 if k>=base else k

    x,y = shorten(q),shorten(h)
    w,v = x*b+r,y*b+t
    out = _central(w,v,b,_upper(w,v,b))
    if out is None:
        raise ArithmeticError("missing transfer")
    return (out + tuple(_placed(_fill(b,q-x,v),w,0))
            + tuple(_placed(_fill(b,h-y,W),0,v,True)))


def _normalized(W,H,b):
    """Sorted walls, coprime tile sides 3 and b>3."""
    if H<3*b:
        return _materialize(optimal_strip(W,H,3,b))
    if H<4*b:
        p = integer_height(W,H,3,b)
        if p is not None:
            return p
        if b%3==1:
            p = one_three(W,H,3,b)
            if p is not None:
                return p[1]
        else:
            for flip,w,h in ((False,W,H),(True,H,W)):
                if h<4*b and (h-b)%3==0:
                    return _materialize(_one_band(w,h,3,b,flip))
    boxes = _reduced(W,H,b)
    if optimum(boxes) != _upper(W,H,b):
        raise ArithmeticError("wrong count on the restored board")
    return boxes


def side_three(A,B,side1,side2):
    """Return an optimal grid tuple. Use the four original dimensions."""
    W,H,a,b,_ = normalized(A,B,side1,side2,1)
    a,b = sorted((a,b))
    if a != 3:
        raise ValueError("requires shorter normalized tile side three")
    if min(W,H)<3 or max(W,H)<b:
        return ()
    if W<H:
        boxes = tuple(map(_flip,_normalized(H,W,b)))
    else:
        boxes = _normalized(W,H,b)
    n = optimum(boxes)
    if not verify_grids(A,B,side1,side2,n,boxes):
        raise ArithmeticError("invalid grid geometry")
    return boxes
