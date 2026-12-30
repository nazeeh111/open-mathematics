"""Exact orientation counts for a rectangular vacancy allowed to slide.

line(W,H,a,b,w,h,D) fixes the lower margin D. The left margin is free.
movable(W,H,a,b,w,h) allows both margins to vary. No restriction on how
hole side lengths divide or are divided by either tile dimension.
All dimensions and margins are integers. The longer tile side is b after
sorting, and the count refers to width-b tiles. Equal sides permit labels.

A successful line call gives a Layout. Its .hole works for every member
of the progression .counts and .pack(k) gives a tiling of that count.
movable returns at most two such witnesses whose counts cover every
attainable count. This is a list of representatives, not all positions.
"""
from dataclasses import dataclass
from itertools import permutations, product
from math import gcd

from one_hole_splits import Plan, Spectrum, verify


def _dimensions(W,H,a,b,w,h):
    if any(type(v) is not int or v<=0 for v in (W,H,a,b,w,h)):
        raise ValueError("expected positive integer dimensions")
    return min(a,b),max(a,b)


def _parts(length,a,b):
    """Write length = a*i + b*j + (ab/g)*t with 0<=i<b/g, 0<=j<a/g."""
    g = gcd(a,b)
    if length%g:
        return None
    A,B,n = a//g,b//g,length//g
    i = n*pow(A,-1,B)%B
    j = n*pow(B,-1,A)%A
    return i,j,(n-A*i-B*j)//(A*B)


def _ship(events,allowed):
    """Ship between at most four vertices, exhausting an endpoint each time."""
    edges = [(x,y) for x in events if events[x]>0
                   for y in events if x<y and events[y]<0 and allowed(y-x)]
    # Prefer full-height strips paired with middle-only strips
    # whenever both the straight and crossed pairings are feasible.
    edges.sort(key=lambda pair: pair[0]-pair[1])
    for order in permutations(edges):
        left = events.copy()
        moves = []
        for x,y in order:
            amount = min(left[x],-left[y])
            if amount:
                moves.append((x,y,amount))
                left[x] -= amount
                left[y] += amount
        if not any(left.values()):
            return moves
    return None


@dataclass(frozen=True)
class _Strip:
    x: int
    low: int
    high: int
    width: int
    kind: str  # horizontal, vertical, or flexible
    amount: int
    i: int     # minimum number of a-steps per route
    t: int     # number of possible increases in that step count per route


@dataclass(frozen=True)
class Layout:
    W: int
    H: int
    a: int
    b: int
    hole: tuple
    counts: Spectrum
    _strips: tuple

    def pack(self,k):
        """At most fourteen grids, or None when k is outside this progression."""
        if k not in self.counts:
            return None
        a,b = self.a,self.b
        g = gcd(a,b)
        period = a*(b//g)
        need = (k-self.counts.first)//self.counts.step
        grids = []
        for strip in self._strips:
            x,y,width = strip.x,strip.low,strip.width
            height = strip.high-y
            if strip.kind == 'horizontal':
                grids.append((x,y,width,height,b,a))
            elif strip.kind == 'vertical':
                grids.append((x,y,width,height,a,b))
            else:
                used = min(need,strip.t*strip.amount)
                need -= used
                whole,tail = divmod(used,strip.amount)
                first = strip.i*a + whole*period
                if first:
                    grids.append((x,y,width,first,b,a))
                y += first
                if tail:
                    part = tail*period
                    grids.append((x,y,part,period,b,a))
                    grids.append((x+part,y,width-part,period,a,b))
                    y += period
                if y < strip.high:
                    grids.append((x,y,width,strip.high-y,a,b))
        plan = Plan(self.hole,tuple(grids))
        if need or not verify(self.W,self.H,a,b,k,plan,self.hole,max_grids=14):
            raise ArithmeticError("invalid grid construction")
        return plan


def line(W,H,a,b,w,h,D):
    """All counts for a hole of size w by h whose lower edge is at height D."""
    a,b = _dimensions(W,H,a,b,w,h)
    if type(D) is not int:
        raise ValueError("expected an integer lower margin")
    if not 0<=D<=H-h or w>W or (W*H-w*h)%(a*b):
        return None
    g = gcd(a,b)
    A,B = a//g,b//g
    inv_a,inv_b = pow(A,-1,B),pow(B,-1,A)
    E = D+h
    # Add coinciding changes first. This includes holes at either end.
    events = {}
    for y,f in ((0,W),(D,-w),(E,w),(H,-W)):
        events[y] = events.get(y,0)+f
    r,s,dr,ds,supply = {},{},{},{},{}
    for y,f in events.items():
        if f%g:
            return None
        z = f//g
        u = r.get(y%a,0)
        v = s.get(y%b,0)
        r[y%a] = (u+z*inv_b)%A
        s[y%b] = (v+z*inv_a)%B
        dr[y] = r[y%a]-u
        ds[y] = s[y%b]-v
        supply[y] = (z-B*dr[y]-A*ds[y])//(A*B)
    if any(r.values()) or any(s.values()):
        return None

    def reachable(z):
        data = _parts(z,a,b)
        return data is not None and data[2]>=0

    horizontal = _ship(dr,lambda z:z%a==0)
    vertical = _ship(ds,lambda z:z%b==0)
    flexible = _ship(supply,reachable)
    if any(moves is None for moves in (horizontal,vertical,flexible)):
        return None
    groups = {name:[] for name in ('A','AB','ABC','B','BC','C')}
    first = room = 0
    for kind,moves,unit in (('horizontal',horizontal,b),('vertical',vertical,a),
                            ('flexible',flexible,a*B)):
        for x,y,amount in moves:
            bands = ('A' if x<D else '') + ('B' if x<=D and y>=E else '') + ('C' if y>E else '')
            i = t = 0
            if kind=='horizontal':
                first += amount*((y-x)//a)
            elif kind=='flexible':
                i,_,t = _parts(y-x,a,b)
                first += A*amount*i
                room += amount*t
            groups[bands].append((x,y,unit*amount,kind,amount,i,t))

    strips = []
    def enter(start,name):
        for record in groups[name]:
            strips.append(_Strip(start,*record))
            start += record[2]
        return start

    # The continuing strips in band A form a prefix. In C they form
    # a prefix and suffix. Thus each single-band gap is contiguous.
    head = enter(0,'ABC')
    base = enter(head,'AB')
    if not D:
        # No material below the middle band. Take the left margin zero.
        L = 0
        tail = enter(w,'B')
    else:
        L = enter(base,'B')
        tail = L+w
    if (enter(tail,'BC')!=W or (D and enter(base,'A')!=W)
            or (E<H and enter(head,'C')!=tail)):
        raise ArithmeticError("strip widths do not balance")
    if D:
        # Put the BC strips on the left by reflection.
        L = W-tail
        strips = [_Strip(W-t.x-t.width,t.low,t.high,t.width,t.kind,t.amount,t.i,t.t)
                  for t in strips]
    step = A*B
    counts = Spectrum(first,first+step*room,step)
    return Layout(W,H,a,b,(L,D,w,h),counts,tuple(strips))


def _representatives(W,H,a,b,w,h):
    """Canonical positions in a coprime instance with a proper hole."""
    def signs(m):
        if w%m==0 or h%m==0:
            return (0,)
        return tuple(e for e in (1,-1)
                     if (W-e*w)%m==0 and (H-e*h)%m==0)

    for e,f in product(signs(a),signs(b)):
        def digit(z):
            i = -z*pow(a,-1,b)%b if f==-1 else 0
            j = -z*pow(b,-1,a)%a if e==-1 else 0
            return a*i+b*j

        x,y = digit(w),digit(h)
        if x==y==0 and _parts(w,a,b)[2]<0 and _parts(h,a,b)[2]<0:
            x = y = a*b
        if x+w<=W and y+h<=H:
            yield x,y


def movable(W,H,a,b,w,h):
    """Return representative layouts for all counts with both coordinates free."""
    a,b = _dimensions(W,H,a,b,w,h)
    if w>W or h>H or (W*H-w*h)%(a*b):
        return ()
    if w==W or h==H:
        # For a full-width gap concatenate the two rectangular pieces.
        choice = line(W,H,a,b,w,h,0)
        return (choice,) if choice else ()
    g = gcd(a,b)
    if any(d%g for d in (W,H,w,h)):
        return ()
    result = []
    reduced = tuple(q//g for q in (W,H,a,b,w,h))
    for x,y in _representatives(*reduced):
        layout = line(W,H,a,b,w,h,y*g)
        if layout is not None:
            if layout.hole[0]!=x*g:
                raise ArithmeticError("noncanonical left margin")
            result.append(layout)
    return tuple(result)


def pack(W,H,a,b,w,h,k,D=None):
    """Construct a plan with either a specified lower margin or neither margin fixed."""
    if type(k) is not int or k<0:
        raise ValueError("expected a nonnegative integer horizontal count")
    if D is not None:
        layout = line(W,H,a,b,w,h,D)
        return layout.pack(k) if layout else None
    for layout in movable(W,H,a,b,w,h):
        if k in layout.counts:
            return layout.pack(k)
    return None
