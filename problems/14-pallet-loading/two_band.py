"""Exact strip optimum with two vertical bands and b < N*a < 2*b.

The upper count uses only integer arithmetic. Each positive witness consists
of a fixed number of integers, and permits indexed access to every grid.
"""
from dataclasses import dataclass, fields

from cyclic import Grid, bar_bound, normalized
from exchanges import _Allocation, _Indexed, _Move
from period import fitting_height


@dataclass(frozen=True)
class _Tail(_Indexed):
    """Supply one indexed move to the two-band exchange timetable."""
    W: int
    a: int
    b: int
    alpha: int
    positive: bool
    v: int
    w: int
    error: int
    first: int
    C: int

    beta = 2
    transpose = False

    @property
    def frame(self):
        return 20*self.a*self.b

    @property
    def r(self):
        return self.W%self.b

    @property
    def moves(self):
        return (int(self.first!=0) + (2*self.v+1 if self.v else 0)
                + (2*self.w-1 if self.positive else 2))

    def _allocation(self):
        P = max(self.first,0)+self.v*self.error
        Q = max(-self.first,0)+(self.v+1)*self.error
        if self.positive:
            P += self.w*self.r
            Q += (self.w-1)*self.r
        else:
            Q += 2*(self.b-self.r)
        return _Allocation(self.a,self.W%self.a,2,self.C,P,Q)

    def _move(self,i):
        d,e = self.b//self.a,self.error
        v,w = self.v,self.w
        F = self.first
        if F:
            if not i:
                return _Move(0,d+(F>0),F,0,0,0,0)
            i -= 1
        P,Q = max(F,0),max(-F,0)

        def walk(i,delta,tail):
            j,back = divmod(i,2)
            length = self.alpha-j if tail else d+1-back
            return _Move(j+back,length,-delta if back else delta,delta,
                         delta if back else 0,P+(j+back)*delta,Q+j*delta)

        if v:
            if i<2*v-1:
                return walk(i,e,False)
            if i==2*v-1:
                return _Move(d,v,-e,e,e,P+v*e,Q+(v-1)*e)
            if i==2*v:
                return _Move(0,d,-e,0,e,P+v*e,Q+v*e)
            P,Q = P+v*e,Q+(v+1)*e
            i -= 2*v+1
        if self.positive:
            return walk(i,self.r,i==2*w-2)
        c = self.b-self.r
        return _Move(i*d,self.alpha-d if i else d,-c,self.r,0,P,Q+i*c)


def _sign(W,N,a,b,positive):
    q,r = divmod(W,b)
    m,s = divmod(W,a)
    C,e = divmod(2*s+(r if positive else -2*(b-r)),a)
    return (q+(not positive))*N+2*m+C,C,e


def _choice(W,N,a,b,positive):
    """Reduce a simultaneous backward exchange, then choose the extra move."""
    n,C,e = _sign(W,N,a,b,positive)
    d,l = divmod(b,a)
    h = N-d
    fused = not positive and h>d
    x = 0
    if fused:
        c = b-W%b
        x = (1+(c*pow(b,-1,a)-1)%a)*b
        W -= 2*x-c
        positive = True
        _,C,z = _sign(W,N,a,b,positive)
        if z!=e or W%b:
            raise ArithmeticError("invalid front rectangle")
    s = W%a
    wc,vc = min(h,a),min(h,d,a)
    P = (wc*(W%b) if positive else 0)+vc*e
    first,peel = 0,False
    if C!=1 or P>=a-s:
        # One walk closes exactly with the remaining waste.
        v = vc if e else 0
        w = wc if positive and W%b else 1
    else:
        v,w = 0,1
        if e>=l:
            first = -b
            C -= d
        elif e>=a-l:
            first = b
            C += d+1
        elif 2*l>a and e>=2*l-a:
            peel = True
            W -= b
            _,C,_ = _sign(W,N,a,b,positive)
            if C not in (0,2):
                raise ArithmeticError("wrong parity after removing a strip")
        else:
            first = b
            C += d
            n -= 1
        e = 0
    return n,x,peel,_Tail(W,a,b,N,positive,v,w,e,first,C)


@dataclass(frozen=True)
class TwoBand:
    """Sufficient data for a uniquely prescribed indexed packing."""
    W: int
    H: int
    a: int
    b: int
    positive: bool
    transpose: bool

    def _parts(self):
        return _choice(self.W,(self.H-2*self.b)//self.a,
                       self.a,self.b,self.positive)

    @property
    def count(self):
        return self._parts()[0]

    @property
    def slots(self):
        return 5+21*self._parts()[3].moves

    def grid_at(self,i):
        """Five initial slots and 21 per move. An empty slot returns None."""
        if type(i) is not int or not 0<=i<self.slots:
            raise IndexError(i)
        _,x,peel,tail = self._parts()
        a,b,W,H = self.a,self.b,self.W,self.H
        if i<4:
            if not x:
                return None
            c = b-W%b
            U = tail.alpha*a
            box = (Grid(0,0,b,a,x//b,tail.alpha),
                   Grid(x-c,2*b,b,a,x//b,tail.alpha),
                   Grid(0,U,a,b,(x-c)//a,2),
                   Grid(x,0,a,b,(x-c)//a,2))[i]
        elif i==4:
            if not peel:
                return None
            box = Grid(W-tail.W-b,0,b,a,1,H//a)
        else:
            m,k = divmod(i-5,21)
            part,run = (1+(k-1)//5,(k-1)%5) if k else (0,0)
            g = tail.grid_at(m,part,run)
            if g is None:
                return None
            box = Grid(W-tail.W+g.x,g.y,g.w,g.h,g.columns,g.rows)
        if not box.columns:
            return None
        if self.transpose:
            return Grid(box.y,box.x,box.h,box.w,box.rows,box.columns)
        return box


def _tests(W,H,a,b):
    """The two arithmetic tests, including the ones usable at any width."""
    if a<3 or not 3*b<=H<4*b or (H-2*b)%a:
        return None
    N = (H-2*b)//a
    d,l = divmod(b,a)
    h = N-d
    out = []
    for plus in (True,False):
        n,C,e = _sign(W,N,a,b,plus)
        s = W%a
        if plus:
            P = h*(W%b)+min(d,h)*e
        else:
            P = min(d,h)*e
            if h>d:
                s = (W-b+W%b)%a
                C = 2*s//a
        good = (C!=1 or P>=a-s or e>=min(l,a-l,2*l%a))
        out.append((n-int(not good),plus))
    n,plus = max(out)
    if n>((W*H-bar_bound(W,H,b))//(a*b)):
        raise ArithmeticError("arithmetic exceeds the bar bound")
    return n,plus


def _axes(A,B,u,v):
    w,h,x,y,_ = normalized(A,B,u,v,1)
    a,b = sorted((x,y))
    w,h = fitting_height(w,a,b),fitting_height(h,a,b)
    for W,H,flip in ((w,h,False),(h,w,True)):
        if W>=b:
            pair = _tests(W,H,a,b)
            if pair is not None:
                yield W,H,a,b,flip,*pair


def two_band_upper(A,B,u,v):
    """Any-width upper bound, or None outside the theorem."""
    return min((z[5] for z in _axes(A,B,u,v)),default=None)


def two_band(A,B,u,v):
    """An exact plan on sufficiently long strips, else None."""
    for W,H,a,b,flip,n,plus in _axes(A,B,u,v):
        N = (H-2*b)//a
        if W < (4*min(N-b//a,a)+4)*20*a*b:
            continue
        plan = TwoBand(W,H,a,b,plus,flip)
        if plan.count!=n or plan._parts()[3].W < (plan._parts()[3].moves+1)*20*a*b:
            raise ArithmeticError("unmet construction bound")
        return plan
    return None


def verify_two_band(A,B,u,v,n,plan):
    """Check the inputs, recipe and count without any iteration over moves."""
    normalized(A,B,u,v,n)
    return (type(plan) is TwoBand and
            all(type(getattr(plan,k.name)) is k.type for k in fields(TwoBand))
            and plan==two_band(A,B,u,v) and plan.count>=n)
