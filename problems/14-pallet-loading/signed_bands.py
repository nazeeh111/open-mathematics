"""Signed residue products and long-strip decisions for pallet loading.

The arithmetic functions do not traverse the bands. Explicit reconstruction
is separate. Coordinates and grids in this module use normalized units.
"""
from dataclasses import dataclass, replace
from math import gcd

from cyclic import Grid, bar_bound, normalized, verify_grids


@dataclass(frozen=True)
class Strip:
    W: int
    H: int
    a: int
    b: int
    sign: int

    @property
    def D(self):
        return (self.sign*self.W) % self.b

    @property
    def F(self):
        return (self.sign*self.H) % self.b

    @property
    def Q(self):
        return (self.W-self.sign*self.D)//self.b

    @property
    def S(self):
        return (self.H-self.sign*self.F)//self.b

    @property
    def product(self):
        return self.D*self.F

    @property
    def upper(self):
        return (self.W*self.H-self.product)//(self.a*self.b)

    @property
    def error(self):
        """Extra area at the candidate count, in units of b."""
        return ((self.W*self.H-self.product)//self.b) % self.a

    def valid(self):
        return (all(type(x) is int for x in (self.W,self.H,self.a,self.b,self.sign))
                and 1 <= self.a < self.b <= min(self.W,self.H)
                and self.sign in (-1,1) and gcd(self.a,self.b) == 1
                and self.D != 0 and self.F != 0)

    def beta(self):
        """Least positive coefficient of b, or zero if unique, or None."""
        t = (self.H*pow(self.b,-1,self.a)-1) % self.a + 1
        if t*self.b <= self.H:
            return t
        return 0 if self.H % self.a == 0 else None


def signs(W,H,a,b):
    """All signs attaining the b bar product, for nonzero remainders."""
    for s in (1,-1):
        board = Strip(W,H,a,b,s)
        if board.valid() and board.product == bar_bound(W,H,b):
            yield board


def _data(t,beta):
    a,b,s = t.a,t.b,t.sign
    m = t.S-beta
    rho = -s*b % a
    first, other = s*(t.error-t.W) % a, -s*t.W % a
    deficit = first+(beta-1)*other-m*t.D
    return m,rho,first,other,deficit


def _sufficient(t,beta):
    """The actual height test from the prefix walk, before relaxation."""
    m,rho,first,other,J = _data(t,beta)
    return (m > 0 and (J <= 0 or t.sign == 1 or m >= 3)
            and t.F >= m*rho + max(0,J)*t.a
            and t.Q > (t.a+t.S+4)**18)


def rule(t):
    """Return a construction, 'excluded', or None for this sign only.

    Exclusion applies only to exact waste D*F with the indicated support.
    A construction realizes the rounded count t.upper.
    """
    if type(t) is not Strip or not t.valid() or t.a < 3:
        return None
    b,a,s = t.b,t.a,t.sign
    beta = t.beta()
    tight = not t.error
    if beta is None:
        return "excluded" if tight else None
    if beta == 0:
        if s == 1 and t.D % a == 0:
            return "corner"
        return "excluded" if tight else None
    if _sufficient(t,beta):
        return "exchanges"
    m = t.S-beta
    if beta == a:
        # H is a multiple of a. Remove whole b-strips to make W one too.
        delta = t.W*pow(b,-1,a) % a
        small = replace(t,W=t.W-delta*b)
        if small.W >= b and (m == 0 or _sufficient(small,beta)):
            return "shortened"
        return None
    if m == 0:
        if t.W % a == 0:
            return "bottom"
        return "excluded" if tight else None
    if (tight and s == -1 and m <= 2 and beta < a
            and m*t.D < beta*(t.W%a)):
        return "excluded"
    return None


def nine(t):
    """At most nine grids. The product count fails by exactly one.

    The two shifting pairs can be placed one above the other. The
    congruence determines a single common abscissa for both shifts.
    """
    if (type(t) is not Strip or not t.valid() or t.sign!=-1
            or t.a<3 or t.D+t.F>=t.b):
        return None
    a,b,W,H,D,F = t.a,t.b,t.W,t.H,t.D,t.F
    beta = t.S-2
    r = W%a
    rho = b%a
    if (not 2<=beta<a or D>r or beta*r!=a+2*D
            or F<2*rho or (F-2*rho)%a):
        return None
    i = D*pow(b,-1,a)%a
    if t.Q<=i:
        return None
    x = i*b
    boxes = []
    y = 0
    for f in (rho,F-rho):
        h = b-f
        boxes.extend((
            Grid(0,y,b,a,i,h//a),
            Grid(0,y+h,a,b,(x-D)//a,1),
            Grid(x-D,y+b,b,a,t.Q-i,h//a),
            Grid(x,y,a,b,(W-r+D-x)//a,1),
        ))
        y += h+b
    if beta>2:
        boxes.append(Grid(0,y,a,b,W//a,beta-2))
    grids = tuple(g for g in boxes if g.columns and g.rows)
    if (t.error or rule(t)!="excluded" or sum(g.columns*g.rows for g in grids)!=t.upper-1
            or not verify_grids(W,H,a,b,t.upper-1,grids)):
        raise ArithmeticError("failed to match the excluded count")
    return grids


def _board(A,B,side1,side2,n):
    w,h,u,v,_ = normalized(A,B,side1,side2,n)
    return max(w,h),min(w,h),min(u,v),max(u,v)


def _direction(W,H,a,b,n):
    parts = tuple(signs(W,H,a,b))
    if not parts or a < 3:
        return None
    if n > parts[0].upper:
        return False
    kinds = [rule(t) for t in parts]
    if any(k is not None and k != "excluded" for k in kinds):
        return True
    if n == parts[0].upper and all(k == "excluded" for k in kinds):
        return False
    if n < parts[0].upper and any(nine(t) is not None for t in parts):
        return True
    return None


def long_decision(A,B,side1,side2,n):
    """True or False decides the original input. None is inconclusive."""
    W,H,a,b = _board(A,B,side1,side2,n)
    first = _direction(W,H,a,b,n)
    if first is not None or W==H:
        return first
    return _direction(H,W,a,b,n)


def verify_rule(A,B,side1,side2,n,t):
    """Verify one signed positive certificate without expanding any move."""
    W,H,a,b = _board(A,B,side1,side2,n)
    return (type(t) is Strip and t.valid() and (t.W,t.H) in ((W,H),(H,W))
            and (t.a,t.b)==(a,b)
            and t.product == bar_bound(W,H,b) and n <= t.upper
            and (rule(t) not in (None,"excluded") or
                 (n < t.upper and nine(t) is not None)))


def _moves(t,beta):
    """Each entry gives two ranks on the horizontal list, a band and a shift."""
    a,b,D,s = t.a,t.b,t.D,t.sign
    m,rho,first,other,J = _data(t,beta)
    if m < 1 or t.F < m*rho+max(0,J)*a:
        raise ValueError("insufficient height for these moves")
    if (t.H-beta*b)%a or J%a:
        raise ValueError("incorrect vertical coefficient")
    if J <= 0:
        # Intersect two interval partitions. O(m+beta) nonempty entries.
        left, band, room = 0,0,first-J
        for i in range(m):
            high = left + b + s*(rho if i+1<m else t.F-(m-1)*rho)
            remaining = D
            while remaining:
                if not room:
                    band += 1
                    room = other
                    if band >= beta:
                        raise ArithmeticError("vertical allocation")
                    continue
                delta = min(room,remaining)
                yield left,high,band,s*delta
                remaining -= delta
                room -= delta
            left = high
        return

    if s < 0 and m < 3:
        raise ValueError("negative sign needs two interior levels")
    band,room = 0,first
    for i in range(D):
        pairs = J if i == 0 else 0
        place = 0
        def forward(z):
            nonlocal band,room,place
            while not room:
                band += 1
                room = other
                if band >= beta:
                    raise ArithmeticError("vertical allocation")
            room -= 1
            start = place
            place += b+s*z
            return start,place,band,s
        if s < 0:
            yield forward(rho)
        for _ in range(pairs):
            yield forward(rho)
            stop = place
            place -= b-s*(a-rho)
            yield place,stop,0,-s
        for _ in range(m-1-int(s<0)):
            yield forward(rho)
        yield forward(t.F-(m-1)*rho-pairs*a)
        if place != t.H-beta*b:
            raise ArithmeticError("prefix walk failed to cover the list")


def exchange_grids(t,beta):
    """Explicit geometric replay. Run only when a and S are affordable.

    It also works below the theorem's width threshold if the computed
    ends fit. A schedule running out of width does not exclude a packing.
    """
    if (not t.valid() or type(beta) is not int or not 1 <= beta < t.S
            or (t.H-beta*t.b)%t.a):
        raise ValueError("invalid signed strip or band count")
    return _execute(t,beta,list(_moves(t,beta)),t.error,t.upper)


def _execute(t,beta,moves,terminal,expected):
    """Realize the supplied signed moves and check geometry and total."""
    a,b,W,H = t.a,t.b,t.W,t.H
    cuts = sorted({0,H-beta*b} | {v for lo,hi,j,d in moves for v in (lo,hi)})
    if (cuts[0] or cuts[-1]!=H-beta*b or any(v%a for v in cuts)):
        raise ArithmeticError("horizontal subdivision")
    # Entries 0..k-1 are horizontal, the others are vertical bands.
    index = {z:i for i,z in enumerate(cuts)}
    k = len(cuts)-1
    heights = [hi-lo for lo,hi in zip(cuts,cuts[1:])] + [b]*beta
    order = list(range(k+beta))
    x = [0]*len(order)
    inverse = pow(b,-1,a)
    boxes = []

    def finish(group,end):
        y = 0
        for j in order:
            if j in group:
                u,v = (b,a) if j<k else (a,b)
                gap = end-x[j]
                if gap<0 or gap%u:
                    raise ArithmeticError("incorrect run length")
                if gap:
                    boxes.append(Grid(x[j],y,u,v,gap//u,heights[j]//v))
            y += heights[j]

    def swap(first,last,delta):
        sub = order[first:last]
        bands = [j for j in sub if j >= k]
        rows = [j for j in sub if j < k]
        if len(bands)!=1 or not rows or bands[0] not in (sub[0],sub[-1]):
            raise ArithmeticError("exchange must use adjacent groups")
        v = bands[0]
        u = sum(heights[j] for j in rows)
        if (u-b)*delta<0:
            raise ArithmeticError("overlap in exchange")
        # Each pair has its own free region from its current starts.
        # Earliest compatible meeting, sometimes earlier than the proof needs.
        least = max(max(x[j] for j in rows),x[v]-delta)
        base = x[rows[0]]
        end = base + ((x[v]-delta-base)*inverse % a)*b
        end = least + (end-least)%(a*b)
        if max(end,end+delta)>W:
            raise ValueError("schedule needs more width")
        finish(set(rows),end)
        finish({v},end+delta)
        x[v] = end
        for j in rows:
            x[j] = end+delta
        order[first:last] = rows+bands if sub[0]==v else bands+rows

    for lo,hi,j,delta in moves:
        i,r = index[lo],index[hi]
        v = k+j
        target = [*range(i),*range(k,v),*range(i,r),v,
                  *range(r,k),*range(v+1,k+beta)]
        for p,want in enumerate(target):
            pos = order.index(want,p)
            while pos>p:
                swap(pos-1,pos+1,0)
                pos -= 1
        swap(i+j,r+j+1,delta)
    for i in order:
        finish({i},W-(terminal if i==k else 0))
    grids = tuple(boxes)
    if not verify_grids(W,H,a,b,expected,grids) or sum(
            g.columns*g.rows for g in grids)!=expected:
        raise ArithmeticError("invalid construction")
    return grids


def signed_grids(t):
    """Reconstruct a positive rule in normalized strip-axis order."""
    kind = rule(t)
    if kind in (None,"excluded"):
        raise ValueError("the arithmetic test supplies no construction")
    W,H,a,b = t.W,t.H,t.a,t.b
    beta = t.beta()
    if kind == "corner":
        boxes = (Grid(0,0,b,a,t.Q,H//a),Grid(t.Q*b,0,a,b,t.D//a,t.S))
    else:
        extra = W*pow(b,-1,a) % a if kind=="shortened" else 0
        small = replace(t,W=W-extra*b)
        if beta==t.S:
            boxes = (Grid(0,0,a,b,small.W//a,beta),
                     Grid(0,beta*b,b,a,small.Q,t.F//a))
        else:
            boxes = exchange_grids(small,beta)
        if extra:
            boxes += (Grid(small.W,0,b,a,extra,H//a),)
    if not verify_grids(W,H,a,b,t.upper,boxes):
        raise ArithmeticError("invalid signed packing")
    return boxes
