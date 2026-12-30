"""Physical indexed packings from Sections 8 and 10 of corner-pairs.tex.

sweep(A, B, u, v) returns an unrestricted optimum under the theorem.
None means that this sufficient construction did not apply.
All grid counts and coordinates use integers. No verification or access
loop runs over the batches, the crossed rows or the tiles.
"""

from dataclasses import dataclass
from math import gcd

from corner_pairs import board
from cyclic import Grid, normalized


def _grid(a,b,x,y,w,h,horizontal):
    u,v = (b,a) if horizontal else (a,b)
    if min(x,y,w,h) < 0 or w%u or h%v:
        raise ArithmeticError("invalid grid dimensions")
    return Grid(x,y,u,v,w//u,h//v)


def _size(grids):
    return sum(g.columns*g.rows for g in grids)


def ordinary_width(t):
    """Least p for the area floor when q = 1. Also sufficient for q >= 1."""
    if type(t) is not int or t < 1:
        raise ValueError("expected a positive integer")
    r,eps = divmod(t,2)
    if eps:
        return r//2 + int(r%4 == 1)
    return r - int(r%2 == 0)


def _compact(runs):
    """The letter 2 marks the horizontal band. Other letters are phases."""
    out = []
    for phase,n in runs:
        if n < 0:
            raise ArithmeticError("negative run length")
        if not n:
            continue
        if out and out[-1][0] == phase:
            out[-1] = (phase, out[-1][1]+n)
        else:
            out.append((phase,n))
    return out


def _batches(t):
    r,odd = divmod(t,2)
    if odd:
        return (r+3)//4
    return r if r%2 else r//2


def _cycle(a,b,t,W,H,j):
    """One constant-size part of the construction at the improved width."""
    sign,m = (b-a)//2,(a+1)//2
    P,C,N,E,D = a*b,((b+1)//2)*a,m*b,((b-1)//2)*a,(m-1)*b
    r,odd = divmod(t,2)
    band = (2,1)
    passages = not odd and bool(r%2)
    stop = _batches(t)
    if not 0 <= j < stop:
        raise IndexError(j)
    last = j+1 == stop
    shift = 0
    if passages:
        x = 2*j*C
        direction = 1 if j%2 == 0 else -1
        runs = [(0,(r-j)//2),band,(1,j),(0,2*m+(r-1-j)//2)]
        if direction < 0:
            runs.reverse()
        ops = [direction,direction]
        if not last:
            ops.append(0)
        if j:
            shift = E
    elif odd:
        s = r-4*j
        x = 0 if not j else C+j*(8*C-2*P)
        tail = (0,2*m+s-1)
        if not j:
            runs = [(0,m),band,tail]
            ops = [-1]
        else:
            runs = [(1,4*j-1),band,(1,m+1),tail]
            ops = []
        # Signs give direction. Magnitudes 1,2,3 give S,B1,B2.
        # A zero restores a rows in the unique sufficiently long run.
        if s == 1:
            ops += [1,1]
        elif s == 2:
            ops += [2,1,-1]
        elif s == 3:
            ops += [2,-1,2,-1]
        else:
            ops += [2,-1,3,-1,0,-1]
            if not last:
                ops += [0]
            ops += [-1]
    else:
        h = r-2*j-2
        x = 4*j*C
        runs = [(0,h+m+1),band,(0,m),(1,2*j)]
        ops = [1,-2,1]
    runs = _compact(runs)
    out = []

    def put(x0,y0,x1,y1,horiz,mirror=False):
        if x0 != x1 and y0 != y1:
            y = H-y1 if mirror else y0
            out.append(_grid(a,b,x0,y,x1-x0,y1-y0,horiz))

    def keep(rows,y,v,up):
        for phase,n in rows:
            put(x+shift+sign*phase,y,v+sign*phase,y+n*b,False,up)
            y += n*b
        return y

    for op in ops:
        if not op:
            # The horizontal band waits at x throughout this operation.
            if shift:
                raise ArithmeticError("restoration at a delayed boundary")
            y = restored = 0
            new = []
            for phase,n in runs:
                if phase == 2:
                    y += C
                    new.append(band)
                elif phase == 1 and n >= a:
                    left = 0 if passages and up else n-a
                    y = keep([(1,left)],y,x+E,False)
                    put(x+sign,y,x+E,y+P,True)
                    y += P
                    y = keep([(1,n-a-left)],y,x+E,False)
                    new.extend(((1,left),(0,a),(1,n-a-left)))
                    restored += 1
                else:
                    y = keep([(phase,n)],y,x+E,False)
                    new.append((phase,n))
            if restored != 1 or y != H:
                raise ArithmeticError("wrong restoration")
            runs = _compact(new)
            shift = E
            continue

        # Local coordinates have fresh rows below the band.
        up = op > 0
        extra = abs(op)-1
        local = runs[::-1] if up else runs
        pos = local.index(band)
        low,high = local[:pos],local[pos+1:]
        spent = low.pop()[1] if low and low[-1][0] == 1 else 0
        if not low or low[-1][0] != 0 or low[-1][1] < m+extra:
            raise ArithmeticError("insufficient fresh rows")
        low[-1] = (0,low[-1][1]-m-extra)
        v = x+C
        y = keep(low,0,v,up)
        top = y+(m+extra+spent)*b
        put(x,top,v+sign,top+C,True,up)
        if keep(high,top+C,v,up) != H:
            raise ArithmeticError("wrong band height")
        if not extra:
            put(x+shift,y,v,y+N,False,up)
            put(x+shift+sign,y+N,v+sign,top,False,up)
            change = [band,(1,spent+m)]
            x,shift = v,0
        else:
            if shift or spent < m-1:
                raise ArithmeticError("invalid reversed pair")
            u = x+a
            base = y+N+extra*b
            put(x,y,u,base,False,up)
            put(x+sign,base,u+sign,base+D,False,up)
            put(x+sign,base+D,v+sign,top,False,up)
            put(u,y+C,v,base-sign,False,up)
            put(u+sign,base-sign,v,base+D,True,up)
            change = [band,(0,m+extra-1),(1,spent+1)]
            x,shift = u,E
        changed = _compact(low+change+high)
        runs = changed[::-1] if up else changed

    if not last and not odd and not passages:
        if runs != [(0,h),(1,m),band,(1,m+1+2*j)] or shift:
            raise ArithmeticError("invalid join")
        y = h*b
        put(x,0,x+P,y,False)
        put(x+sign,y,x+N,y+N,False)
        put(x,y+N,x+N,y+N+C,True)
        put(x+sign,y+N+C,x+N,y+C+P,False)
        put(x+N,y,x+P,y+C+P,True)
        put(x+sign,y+C+P,x+P+sign,H,False)
    elif last:
        y = 0
        for phase,n in runs:
            if phase == 2:
                put(x,y,W,y+C,True)
                y += C
            elif phase == 1:
                put(x+shift+sign,y,W,y+n*b,False)
                y += n*b
            else:
                raise ArithmeticError("unspent row at the wall")
        if y != H:
            raise ArithmeticError("wrong terminal height")
    return tuple(out)


@dataclass(frozen=True, slots=True)
class Sweep:
    A: int
    B: int
    u: int
    v: int
    transpose: bool
    a: int
    t: int
    p: int
    q: int

    @property
    def count(self):
        return board(self.a,self.t,self.p,self.q)[-1]

    @property
    def dual(self):
        return self.p < ordinary_width(self.t)

    @staticmethod
    def _turn(gs):
        return tuple(Grid(g.y,g.x,g.h,g.w,g.rows,g.columns) for g in gs)

    def _batch(self,j):
        if self.dual:
            W,H = board(self.a,self.t,1,self.q)[:2]
            return self._turn(_cycle(self.a+2,self.a,self.t,H,W,j))
        W,H = board(self.a,self.t,self.p,1)[:2]
        return _cycle(self.a,self.a+2,self.t,W,H,j)

    def _extension(self):
        a,b = self.a,self.a+2
        if self.dual:
            w = (self.p-1)*a*b
            if not w:
                return ()
            x,H = board(a,self.t,1,self.q)[:2]
            y = H-(a+3)//2*a
            return (_grid(a,b,x,0,w,y,False),_grid(a,b,x,y,w,H-y,True))
        h = (self.q-1)*a*b
        if not h:
            return ()
        W,H = board(a,self.t,self.p,1)[:2]
        x = W-(a+1)//2*b
        return (_grid(a,b,0,H,x,h,False),_grid(a,b,x,H,W-x,h,True))

    @property
    def batches(self):
        return _batches(self.t)

    def _prefix(self,j):
        if not 0 <= j <= self.batches:
            raise IndexError(j)
        if not j:
            return 0
        total = _size(self._batch(0))
        stop = min(j,self.batches-1)
        for start in (1,2):
            if start >= stop:
                continue
            count = (stop+1-start)//2
            first = _size(self._batch(start))
            end = _size(self._batch(start+2*(count-1)))
            total += (first+end)*count//2
        if j == self.batches and j > 1:
            total += _size(self._batch(j-1))
        return total

    def tile_at(self,index):
        """An individual tile in physical units, indexed from zero."""
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError("tile outside packing")
        n = self.batches
        left,right = 0,n+1
        while right-left > 1:
            mid = (left+right)//2
            if self._prefix(mid) <= index:
                left = mid
            else:
                right = mid
        index -= self._prefix(left)
        for g in self._batch(left) if left<n else self._extension():
            if index >= g.columns*g.rows:
                index -= g.columns*g.rows
                continue
            row,col = divmod(index,g.columns)
            x,y,w,h = g.x+col*g.w,g.y+row*g.h,g.w,g.h
            if self.transpose:
                x,y,w,h = y,x,h,w
            d = gcd(self.u,self.v)
            return Grid(x*d,y*d,w*d,h*d,1,1)
        raise ArithmeticError("missing tile")


def sweep(A,B,u,v):
    """Find an unrestricted optimum by passages or paired crossings."""
    W,H,a,b,_ = normalized(A,B,u,v,1)
    a,b = sorted((a,b))
    if a < 5 or a%2 != 1 or b != a+2:
        return None
    P = a*b
    for w,h,flip in ((W,H,False),(H,W,True)):
        t = h%a
        if not 2 <= t <= a-2:
            continue
        x,y = board(a,t,0,0)[:2]
        p,rx = divmod(w-x,P)
        q,ry = divmod(h-y,P)
        if rx or ry or min(p,q) < 1 or max(p,q) < ordinary_width(t):
            continue
        return Sweep(A,B,u,v,flip,a,t,p,q)
    return None


def check(A,B,u,v,n,plan):
    """Check one claimed positive certificate without expanding the layout."""
    try:
        normalized(A,B,u,v,n)
        if type(plan) is not Sweep:
            return False
        if type(plan.transpose) is not bool or any(type(x) is not int for x in (
                plan.A,plan.B,plan.u,plan.v,plan.a,plan.t,plan.p,plan.q)):
            return False
        return (plan == sweep(A,B,u,v) and n <= plan.count
                and plan._prefix(plan.batches)+_size(plan._extension()) == plan.count)
    except (ValueError,AttributeError):
        return False


def decide(A,B,u,v,n):
    """Return True, False or None on the original unrestricted decision.

    Only area, vacancy descents and the two ranks can reject a request.
    The class upper bound in corner_pairs.bounds has no role in a rejection.
    """
    from corner_pairs import bounds

    W,H,a,b,_ = normalized(A,B,u,v,n)
    upper = W*H//(a*b)
    if n > upper:
        return False
    z = bounds(A,B,u,v)
    if z is None:
        return None
    if n <= z.lower:
        return True
    if n == upper and z.t >= 2:
        r,e = divmod(z.t,2)
        for p,q in ((z.p,z.q),(z.q,z.p)):
            if q == 0 or r > p*(2*q-1+e)+p%2:
                return False
    plan = sweep(A,B,u,v)
    if plan is not None:
        if not check(A,B,u,v,n,plan):
            raise ArithmeticError("passage verification failed")
        return True
    return None
