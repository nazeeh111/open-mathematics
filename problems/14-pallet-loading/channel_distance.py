"""Exact distance and physical tile access in a full channel with fixed ranks.

A Spec describes two marked columns, in order from bottom to top.
Coordinates in the record use the normalized units. A Phase(n,r,s)
lists n phases beginning at r with step s modulo the width of a tile.
A Weave(i,j,t) denotes t copies of A^i B^j. A has height a and width b.
Each genuinely repeated mixed weave must use the same (i,j) on the
two sides whenever both ends use repetitions. The article gives a
fixed-dimensional integer program in the more general case.

Reader.tile_at uses the original dimensions and returns one physical tile.
verify accepts only the stated certificate class. Failure leaves other
packings open. All exposed indices start at zero.
"""
from dataclasses import dataclass
from math import gcd

from cyclic import Grid, normalized
from thin import floor_sum
from three import floor_hull


@dataclass(frozen=True, slots=True)
class Phase:
    n: int
    start: int
    step: int = 0


@dataclass(frozen=True, slots=True)
class Weave:
    a_run: int
    b_run: int
    copies: int = 1


@dataclass(frozen=True, slots=True)
class Spec:
    rows_a: tuple
    rows_b: tuple
    left: tuple
    right: tuple
    distance: int
    offset: int
    transpose: bool = False
    outside: tuple = ()


def _check(ok):
    if not ok:
        raise ValueError("invalid channel or unsupported weave")


def _valid(values):
    return all(type(v) is int and v >= 0 for v in values)


def _index(i, n):
    if type(i) is not int or not 0 <= i < n:
        raise IndexError("index out of range")


def _ceil(u, v):
    return -((-u)//v)


def _reverse(phases, w):
    return tuple(Phase(p.n, (p.start+(p.n-1)*p.step)%w, -p.step%w)
                 for p in reversed(phases))


class _Sequence:
    """Lifts of phase progressions and counts by rank prefix."""

    def __init__(self, rows, w, h, sign):
        _check(type(rows) is tuple)
        self.rows, self.w, self.h, self.n = rows, w, h, 0
        self.pieces = []
        inverse = pow(h, -1, w)
        prev = None
        run = u = 0
        for p in rows:
            _check(type(p) is Phase and _valid((p.n,p.start,p.step)))
            _check(p.n > 0 and p.start < w and p.step < w)
            run = (run if prev == p.start else 0) + (1 if p.step else p.n)
            _check(run < w)  # no deletion in this projection
            if prev is None:
                u = h*((p.start*inverse)%w)
            else:
                u += sign*h*((sign*(p.start-prev)*inverse)%w)
            du = sign*h*((sign*p.step*inverse)%w)
            self.pieces.append((self.n, u, du))
            prev = (p.start+(p.n-1)*p.step)%w
            if p.step and p.n >= 2:
                run = 1
            u += du*(p.n-1)
            self.n += p.n

    def lift(self, i):
        _index(i, self.n)
        for x,u,du in reversed(self.pieces):
            if i >= x:
                return u+(i-x)*du
        raise ArithmeticError

    def prefix(self, ranks, limit):
        """Sum over the first ranks of floor((limit-phase)/w)."""
        _check(0 <= ranks <= self.n)
        s = 0
        for p in self.rows:
            n = min(ranks,p.n)
            s += floor_sum(n,self.w,-p.step,limit-p.start)
            s += floor_sum(n,self.w,p.step,p.start)
            ranks -= n
            if not ranks:
                break
        return s

    def count(self, ranks, distance):
        return ranks+self.prefix(ranks,distance)-self.prefix(ranks,0)

    def fits(self, offset, distance, width):
        # Initial origin >= -offset, final origin + w <= width-offset.
        # No origin lies in (0,w-offset) modulo w at the first column.
        # No start occurs in (width-offset-w,distance] at the last.
        w = self.w
        if offset < w-1 and self.prefix(self.n,w-offset-1) > self.prefix(self.n,0):
            return False
        return self.prefix(self.n,distance) <= self.prefix(self.n,width-offset-w)


@dataclass(frozen=True, slots=True)
class _Corners:
    i: int
    j: int
    di: int
    dj: int
    length: int
    value: int
    slope: int


class _Order:
    """The row with index i has before(i) letters B below it."""

    def __init__(self, packets, a_count, b_count):
        _check(type(packets) is tuple)
        self.packets = packets
        self.sizes = set()
        self.ab, self.ba = [], []
        u = v = 0
        last = ''
        for packet in packets:
            _check(type(packet) is Weave)
            i,j,t = packet.a_run,packet.b_run,packet.copies
            _check(_valid((i,j,t)) and i+j > 0 and t > 0)
            if last == 'A' and not i:
                self.ab.append((u-1,v,1,1,1))
            if last == 'B' and i:
                self.ba.append((u,v-1,1,1,1))
            if i and j:
                self.ab.append((u+i-1,v,i,j,t))
                if t > 1:
                    self.ba.append((u+i,v+j-1,i,j,t-1))
                    self.sizes.add((i,j))
            last = 'B' if j else 'A'
            u += i*t
            v += j*t
        _check(u == a_count and v == b_count)

    def before(self, i):
        v = 0
        for p in self.packets:
            if i < p.copies*p.a_run:
                return v+(i//p.a_run)*p.b_run
            i -= p.copies*p.a_run
            v += p.copies*p.b_run
        raise IndexError

    def abefore(self, j):
        u = 0
        for p in self.packets:
            if j < p.copies*p.b_run:
                return u+(j//p.b_run+1)*p.a_run
            j -= p.copies*p.b_run
            u += p.copies*p.a_run
        raise IndexError


def _corners(families, A, B, mirror):
    for i,j,d,e,n in families:
        if mirror:
            i = A.n-1-i-(n-1)*d
            j = B.n-1-j-(n-1)*e
        cuts = {0,n}
        for start,slope,pieces in ((i,d,A.pieces),(j,e,B.pieces)):
            for k,_,_ in pieces:
                z = _ceil(k-start,slope)
                if 0 < z < n:
                    cuts.add(z)
        indices = sorted(cuts)
        for l,r in zip(indices,indices[1:]):
            x,y = i+d*l,j+e*l
            value = A.lift(x)+B.lift(y)
            slope = A.lift(x+d)+B.lift(y+e)-value if r-l > 1 else 0
            yield _Corners(x,y,d,e,r-l,value,slope)


def _minimum(c, i, j):
    """Smallest source lift with A index >= i and B index <= j."""
    low = max(0,_ceil(i-c.i,c.di))
    high = min(c.length-1,(j-c.j)//c.dj)
    if low > high:
        return None
    return c.value+c.slope*(low if c.slope>=0 else high)


def _best(c, d, p):
    """Last exchange forced by a pair of arithmetic corner lists."""
    if d.length == 1:
        u = _minimum(c,d.i,d.j)
        return 0 if u is None else d.value-p*((u-1)//p)
    if c.length == 1:
        lo,hi = max(0,_ceil(c.j-d.j,d.dj)), min(d.length-1,(c.i-d.i)//d.di)
        if lo > hi:
            return 0
        return d.value+d.slope*(hi if d.slope>=0 else lo)-p*((c.value-1)//p)
    _check((c.di,c.dj)==(d.di,d.dj))
    # Write x for the target index. Allowed source indices are
    # [x+l,x+r] intersected with [0,n-1]. Select the smaller lift.
    l,r = _ceil(d.i-c.i,c.di), (d.j-c.j)//c.dj
    lo,hi = max(0,-r), min(d.length-1,c.length-1-l)
    if lo>hi or l>r:
        return 0
    if c.slope >= 0:
        branches = ((lo,min(hi,-l),0,0),(max(lo,-l+1),hi,1,l))
    else:
        t = c.length-1-r
        branches = ((lo,min(hi,t),1,r),(max(lo,t+1),hi,0,c.length-1))
    best = 0
    for x,y,m,k in branches:
        if x>y:
            continue
        intercept = p-c.value-c.slope*(m*x+k)
        for z,w in floor_hull(-c.slope*m,intercept,p,y-x):
            best = max(best,d.value+d.slope*(x+z)+p*w)
    return best

class _Direction:
    def __init__(self, A, B, left, right, mirror):
        self.A,self.B = A,B
        self.p = A.w*B.w
        self.sources = tuple(_corners(left.ba if mirror else left.ab,A,B,mirror))
        targets = tuple(_corners(right.ab if mirror else right.ba,A,B,mirror))
        self.distance = max((_best(s,d,self.p) for s in self.sources
                             for d in targets),default=0)

    def cut(self, i, j):
        start = min(v for s in self.sources if (v := _minimum(s,i,j)) is not None)
        return self.A.lift(i)+self.B.lift(j)-self.p*((start-1)//self.p)


def _prefix(n, predicate):
    """Length of a true initial segment, given an index test."""
    lo,hi = 0,n
    while lo<hi:
        m = (lo+hi)//2
        if predicate(m):
            lo = m+1
        else:
            hi = m
    return lo


class Channel:
    """The fastest schedule. Coordinates are relative to the left marked column."""

    def __init__(self, a, b, rows_a, rows_b, left, right):
        _check(_valid((a,b)) and 2 <= a < b and gcd(a,b)==1)
        self.A = A = _Sequence(rows_a,b,a,-1)
        self.B = B = _Sequence(rows_b,a,b,1)
        self.height = A.n*a+B.n*b
        _check(self.height>0)
        self.left = _Order(left,A.n,B.n)
        self.right = _Order(right,A.n,B.n)
        ss,ts = self.left.sizes,self.right.sizes
        _check(not ss or not ts or len(ss|ts)==1)
        self.up = _Direction(A,B,self.left,self.right,False)
        self.down = _Direction(_Sequence(_reverse(rows_a,b),b,a,-1),
                               _Sequence(_reverse(rows_b,a),a,b,1),
                               self.left,self.right,True)
        self.minimum = max(self.up.distance,self.down.distance)

    def cut(self, i, j):
        """Earliest exchange of A_i with B_j, or None if their order agrees."""
        _index(i,self.A.n)
        _index(j,self.B.n)
        x,y = self.left.before(i),self.right.before(i)
        if x <= j < y:
            return self.up.cut(i,j)
        if y <= j < x:
            return self.down.cut(self.A.n-1-i,self.B.n-1-j)
        return None

    def below(self, i, j, x):
        """Whether B_j lies below A_i in column x of the earliest schedule."""
        _check(type(x) is int and x >= 0)
        t = self.cut(i,j)
        return (j < self.left.before(i)) != (t is not None and x >= t)

    def origins(self, distance):
        """Number of tiles meeting columns 0 through distance, inclusive."""
        _check(type(distance) is int and distance >= self.minimum)
        return sum(s.count(s.n,distance) for s in (self.A,self.B))

    def tile_at(self, distance, index):
        _index(index,self.origins(distance))
        for z,seq in enumerate((self.A,self.B)):
            total = seq.count(seq.n,distance)
            if index >= total:
                index -= total
                continue
            i = _prefix(seq.n,lambda k: seq.count(k+1,distance) <= index)
            rank = index-seq.count(i,distance)
            x = rank*seq.w-((-seq.lift(i))%seq.w)
            active = max(x,0)
            if z:
                below = _prefix(self.A.n,lambda j: not self.below(j,i,active))
                y = i*seq.h+below*self.A.h
            else:
                below = _prefix(self.B.n,lambda j: self.below(i,j,active))
                y = i*seq.h+below*self.B.h
            return Grid(x,y,seq.w,seq.h,1,1)
        raise ArithmeticError

    def margin(self, g, s):
        """Test a grid against the first or last incident tile on each rank."""
        xmax,ymax = g.x+g.w*g.columns,g.y+g.h*g.rows
        if g.y >= self.height:
            return
        left = xmax <= s.offset
        _check(left or g.x > s.offset+s.distance)
        end = self.left if left else self.right
        for seq,other,other_count in ((self.A,self.B,end.before),
                                      (self.B,self.A,end.abefore)):
            def bottom(i):
                return seq.h*i+other.h*other_count(i)
            lo = _prefix(seq.n,lambda i: bottom(i)+seq.h <= g.y)
            hi = _prefix(seq.n,lambda i: bottom(i) < ymax)
            def sums(lim):
                return seq.prefix(hi,lim)-seq.prefix(lo,lim)
            if left:
                spare = s.offset-xmax
                _check(spare >= seq.w-1 or sums(seq.w-spare-1)==sums(0))
            else:
                _check(sums(s.distance) <= sums(g.x-s.offset-seq.w))


class Reader:
    """A YES witness in the original physical pallet, with optional margins."""

    def __init__(self, A, B, u, v, witness):
        W,H,a,b,_ = normalized(A,B,u,v,1)
        _check(type(witness) is Spec)
        s = witness
        _check(type(s.transpose) is bool and _valid((s.distance,s.offset)))
        if s.transpose:
            W,H = H,W
        a,b = sorted((a,b))
        self.channel = c = Channel(a,b,s.rows_a,s.rows_b,s.left,s.right)
        _check(c.height<=H and s.offset+s.distance<W)
        _check(all(r.fits(s.offset,s.distance,W) for r in (c.A,c.B)))
        self.count = self.inside = c.origins(s.distance)
        _check(type(s.outside) is tuple)
        boxes = []
        for grid in s.outside:
            _check(type(grid) is Grid)
            _check(_valid((grid.x,grid.y,grid.w,grid.h,grid.columns,grid.rows)))
            _check((grid.w,grid.h) in ((a,b),(b,a)) and grid.columns and grid.rows)
            x,y = grid.x,grid.y
            X,Y = x+grid.columns*grid.w,y+grid.rows*grid.h
            _check(X<=W and Y<=H)
            for l,d,r,t in boxes:
                _check(X<=l or Y<=d or r<=x or t<=y)
            boxes.append((x,y,X,Y))
            c.margin(grid,s)
            self.count += grid.columns*grid.rows
        self.witness,self.g = s,gcd(u,v)

    def tile_at(self,index):
        _index(index,self.count)
        s = self.witness
        if index < self.inside:
            t = self.channel.tile_at(s.distance,index)
            x,y,w,h = t.x+s.offset,t.y,t.w,t.h
        else:
            index -= self.inside
            for box in s.outside:
                amount = box.columns*box.rows
                if index < amount:
                    i,j = divmod(index,box.columns)
                    w,h = box.w,box.h
                    x,y = box.x+j*w,box.y+i*h
                    break
                index -= amount
            else:
                raise ArithmeticError
        if s.transpose:
            x,y,w,h = y,x,h,w
        g = self.g
        return Grid(g*x,g*y,g*w,g*h,1,1)


def verify(A,B,u,v,n,witness):
    """A negative reply rejects this witness only."""
    try:
        normalized(A,B,u,v,n)
        return Reader(A,B,u,v,witness).count >= n
    except (ValueError,AttributeError):
        return False
