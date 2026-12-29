"""Interlaced probes and ordered groups for binary pallet loading.

bounds(A,B,u,v) returns (upper, plan), with None for an unavailable
component. The integer plan.count certifies a lower bound. Coordinates
use the normalized units and the original order of the two board axes.
verify(A,B,u,v,n,plan) rechecks the certificate without expanding it.
The optional grid reader and replay are separate from that test.
"""
from dataclasses import dataclass, fields

from cyclic import Grid, normalized
from distant import _compact
from thin import floor_sum


def _ceil(x,y):
    return -(-x//y)


def _minimum(n,m,slope,start):
    """Minimum of (slope*i+start) mod m over 0 <= i < n."""
    if n<1 or m<1:
        raise ValueError("empty progression or zero modulus")
    base=floor_sum(n,m,slope,start)
    lo,hi=-1,m-1
    while hi>lo+1:
        mid=(lo+hi)//2
        if base>floor_sum(n,m,slope,start-mid-1):
            hi=mid
        else:
            lo=mid
    return hi


def _groups(t,order):
    """Lengths and sizes of the two constant stretches of stage sizes."""
    h=min(t.n,t.h)
    if not h or order not in (1,-1):
        raise ValueError("no stage schedule")
    d,r=divmod(t.n,h)
    blocks=((r,d+1),(h-r,d))
    return blocks[::order]


def _missing(t,order):
    """Exact loss in tiles in the closing gaps, by two floor sums per block."""
    n,tau,L,b=t.n,t.tau,t.L,t.b
    total=0
    for length,step in _groups(t,order):
        start=-n*tau
        slope=step*tau
        base=max(0,_ceil(slope-t.F,b))
        limit=base*b-slope+t.F
        total+=base*length
        if limit<L-1:
            total+=floor_sum(length,L,slope,start+L-1-limit)
            total-=floor_sum(length,L,slope,start)
        n-=step*length
    return total


@dataclass(frozen=True)
class Data:
    W: int
    H: int
    a: int
    b: int
    flip: bool
    beta: int
    m: int
    k: int
    z: int
    L: int
    tau: int
    q: int
    n: int

    @property
    def D(self):
        return self.W%self.b

    @property
    def F(self):
        return self.H%self.b

    @property
    def h(self):
        return self.D//self.a

    @property
    def delta(self):
        return self.D%self.a

    @property
    def Q(self):
        return self.W//self.b

    @property
    def U(self):
        return self.H-self.beta*self.b

    @property
    def excess(self):
        return (self.beta*self.W+self.m*self.D)%self.a

    @property
    def upper(self):
        return (self.W*self.H-self.D*self.F)//(self.a*self.b)


def _data(W,H,a,b,flip):
    if not 1<a<b<=min(W,H):
        return None
    D,F=W%b,H%b
    if not (D and F and D+F<b and D%a):
        return None
    beta=H*pow(b,-1,a)%a
    m=H//b-beta
    if not 1<=beta<m<a:
        return None
    L=_minimum(beta,a,-b,-b)
    tau=_minimum(beta,a,b,b)
    k,z=-L*pow(b,-1,a)%a,tau*pow(b,-1,a)%a
    if not (1<=k<=beta and 1<=z<=beta and z*L+k*tau==a and k+z>beta):
        raise ArithmeticError("inconsistent modular minima")
    q,r=divmod(m*tau+z*F,a)
    n,s=divmod(m*L-k*F,a)
    if r or s or q*k+n*z!=m or q*L-n*tau!=F:
        raise ArithmeticError("inconsistent height counts")
    if not (q>0 and n>0):
        return None
    return Data(W,H,a,b,flip,beta,m,k,z,L,tau,q,n)


def _upper(t):
    """Test the rounded bar count by interlacing the two column samples."""
    a,b,h,e=t.a,t.b,t.h,t.excess
    if e>=min(t.delta,a-t.delta,b-t.D-t.F):
        return t.upper
    p=_minimum(t.m,a,-b,-b)
    if e<min(p,t.tau):
        # No column of a clean ordinary sample can have a nonzero shift.
        return t.upper-int(h*t.F<t.n*t.tau)
    index=-p*pow(b,-1,a)%a
    extra=e*(t.L*index-t.k*p)//(a*p)
    limit=h*t.F+(h+2)*e+t.tau*extra
    return t.upper-int(limit<t.n*t.tau)


def _debt(t):
    a,W=t.a,t.W
    cuts=sorted({0,t.k,t.z,t.beta})
    return sum((j-i)*((W+t.delta*((i<t.k)*t.q+(i<t.z)*t.n))%a)
               for i,j in zip(cuts,cuts[1:]))


@dataclass(frozen=True)
class Plan:
    board: Data
    method: str
    order: int
    count: int


def _plans(t):
    """Three grids always work. Other entries require a valid stage count."""
    a,b=t.a,t.b
    basic=t.Q*(t.U//a)+t.h*t.m+(t.W//a)*t.beta
    yield Plan(t,"grids",0,basic)
    if not t.h:
        return
    missing,order=min((_missing(t,s),s) for s in (1,-1))
    loss=_debt(t)
    count=(t.W*t.H-t.D*t.F-b*loss)//(a*b)-missing
    T=t.q+t.n
    if t.beta==1:
        stride=-t.delta*pow(b,-1,a)%a
        if t.Q>=T*stride+1:
            yield Plan(t,"sweep",order,count)
        return
    # Each of T frames has room for T upward and T downward exchanges.
    base=(4*T+4)*a*b*T
    if t.W>=base+2*a*b:
        yield Plan(t,"packets",order,count)
    # A closed correction uses only the indexed tail in arc_schedule.
    if (loss!=t.excess and t.excess and b//a>=a*t.beta and
            t.U//a>=b//a+a*t.beta and
            t.W>=base+(2*a*t.beta+1)*(32*t.beta+40)*a*b+2*a*b):
        yield Plan(t,"correction",order,t.upper-missing)


def bounds(A,B,u,v):
    """Bound the optimum on the two possible orientations of the strip.

    A missing upper or lower bound is inconclusive. A plan is sufficient
    at every positive count up to and including plan.count.
    """
    W,H,a,b,flip=_compact(A,B,u,v)
    upper=best=None
    for w,h,transposed in ((W,H,flip),(H,W,not flip)):
        data=_data(w,h,a,b,transposed)
        if data is None:
            continue
        value=_upper(data)
        upper=value if upper is None else min(upper,value)
        for plan in _plans(data):
            if best is None or plan.count>best.count:
                best=plan
    if best is not None and best.count>upper:
        raise ArithmeticError("inconsistent interlaced bounds")
    return upper,best


def verify(A,B,u,v,n,plan):
    """Check the selected plan for this input. Failure is inconclusive."""
    normalized(A,B,u,v,n)
    if (type(plan) is not Plan or type(plan.board) is not Data
            or type(plan.method) is not str or type(plan.order) is not int
            or type(plan.count) is not int or n>plan.count
            or any(type(getattr(plan.board,f.name)) is not
                   (bool if f.name=="flip" else int) for f in fields(Data))):
        return False
    return bounds(A,B,u,v)[1]==plan


def _index(i,end):
    if type(i) is not int or not 0<=i<end:
        raise IndexError(i)


class Schedule:
    """A reader indexed by frame, part and run, all starting at zero.

    Empty positions return None. Iterating over all positions is useful
    for tests only. A query itself takes polynomial bit time.
    """
    def __init__(self,A,B,u,v,*,plan=None):
        if plan is None:
            plan=bounds(A,B,u,v)[1]
        if plan is None or not verify(A,B,u,v,1,plan):
            raise ValueError("no certified interlaced layout")
        self.plan=plan
        t=self.t=plan.board
        self.count=plan.count
        self.T=t.q+t.n
        self.tail=None
        self.h=min(t.n,t.h) if plan.order else 0
        self.P=t.D-t.delta-self.h*t.a
        self.alpha=(t.k*t.b+t.L)//t.a
        self.gamma=(t.z*t.b-t.tau)//t.a
        self.stride=-t.delta*pow(t.b,-1,t.a)%t.a
        self.width=(4*self.T+4)*t.a*t.b
        self.tail_width=(32*t.beta+40)*t.a*t.b
        self.frames=1
        if plan.method!="grids":
            self.frames+=self.h*2
            self.frames+=1 if plan.method=="sweep" else self.T
            self.frames+=int(plan.method=="packets")
        if plan.method=="correction":
            from arc_schedule import _walk
            cuts=sorted({0,t.k,t.z,t.beta})
            z=tuple((j-i,-t.delta*((i<t.k)*t.q+(i<t.z)*t.n))
                    for i,j in zip(cuts,cuts[1:]))
            self.tail,_=_walk(z,t.W,t.a,t.b,t.U//t.a,0,t.W,t.excess,closed=True)
            self.frames+=self.tail[0]

    def _left(self,j):
        """Numbers of positive and negative groups with date >= j."""
        t=self.t
        if j==0:
            return t.q,t.n
        count=t.n
        elapsed=j-1
        for length,step in _groups(t,self.plan.order):
            count-=step*min(length,elapsed)
            elapsed=max(0,elapsed-length)
        return _ceil(count*t.tau,t.L),count

    def _first(self,j):
        return self.T-sum(self._left(j))

    def _date(self,done):
        """First date by which at least done negative groups have moved."""
        total=0
        for length,step in _groups(self.t,self.plan.order):
            if done<=length*step:
                return total+max(0,_ceil(done,step))
            done-=step*length
            total+=length
        raise ArithmeticError("negative rank outside the table")

    def _group(self,r):
        """Sign, date, positive and negative counts before group r."""
        _index(r,self.T)
        t=self.t
        lo=self._date(t.n-(self.T-r-1)*t.L//(t.L+t.tau))
        q,n=self._left(lo)
        offset=r-self._first(lo)
        negatives=n-self._left(lo+1)[1]
        return (offset>=negatives,lo,t.q-q+max(0,offset-negatives),
                t.n-n+min(negatives,offset))

    def _elevation(self,r):
        if r==self.T:
            return self.t.U
        _,_,q,n=self._group(r)
        return self.t.a*(q*self.alpha+n*self.gamma)

    def _initial(self,r):
        return self.P+self.t.a*self._group(r)[1]

    def _shift(self,r):
        return self.t.delta-(not self._group(r)[0])*self.t.a

    def _final(self,r):
        return self._initial(r)+self._shift(r)

    def _gap(self,i,opening):
        t=self.t
        q,n=self._left(i)
        if opening:
            width=t.a if i else self.P
            if not width:
                return None
            x=self.P+(i-1)*t.a if i else 0
            y=t.U-t.a*(q*self.alpha+n*self.gamma)
            if self.plan.method=="sweep":
                y+=t.b
            height=q*t.k+n*t.z
        else:
            q,n=t.q-q,t.n-self._left(i+1)[1]
            width=t.a
            right=t.Q*t.b if self.plan.method=="sweep" else self.width*self.T
            x=right+self.P+(i-1)*t.a+t.delta
            y=0
            height=q*t.k+n*t.z
            height-=max(0,_ceil(n*t.tau-q*t.L,t.b))
        return Grid(x,y,t.a,t.b,width//t.a,height) if height else None

    def _sweep(self,j,r):
        t=self.t
        if j==self.T:
            x1=self._initial(self.T-1)+self.T*self.stride*t.b
            return _grid(x1,t.U,t.a,t.b,t.W-(t.W-x1)%t.a,1)
        y=self._elevation(j)
        w=self._initial(j)
        x=w+(j+1)*self.stride*t.b
        row=self.alpha if self._group(j)[0] else self.gamma
        if r==0:
            return _grid(w,y+t.b,t.b,t.a,x,row)
        if r==1:
            return _grid(x+self._shift(j),y,t.b,t.a,t.Q*t.b+self._final(j),row)
        prev=self._initial(j-1)+j*self.stride*t.b if j else 0
        return _grid(prev,y,t.a,t.b,x+self._shift(j),1)

    def _rank(self,j):
        """Order of corrections with the larger packet first."""
        positive,_,q,n=self._group(j)
        qfirst=self.t.k>=self.t.z
        if positive:
            return q+(0 if qfirst else self.t.n)
        return n+(self.t.q if qfirst else 0)

    def _focus(self,i):
        t=self.t
        qfirst=t.k>=t.z
        positive=(i<(t.q if qfirst else t.n))==qfirst
        r=i-(0 if positive==qfirst else (t.q if qfirst else t.n))
        day=self._date(t.n-(t.q-r-1)*t.L//t.tau if positive else r+1)
        q,n=self._left(day)
        if positive:
            lo=r+t.n-self._left(day+1)[1]
        else:
            lo=r+t.q-q
        if self._rank(lo)!=i:
            raise ArithmeticError("failed inverse group lookup")
        return lo

    def _bands(self,i):
        """Vertical packets in a frame. The first is the moving one."""
        t=self.t
        first=t.k if t.k>=t.z else t.z
        second=min(t.k,t.z)
        split=t.q if t.k>=t.z else t.n
        active=first if i<split else second
        cuts=sorted({0,active,first,t.beta})
        q=min(i,t.q) if t.k>=t.z else max(0,i-t.n)
        n=i-q
        return tuple((l,h-l,-t.delta*((q if l<t.k else 0)+(n if l<t.z else 0)))
                     for l,h in zip(cuts,cuts[1:]))

    def _packet(self,i,j,r):
        t=self.t
        a,b,p=t.a,t.b,t.a*t.b
        f=self._focus(i)
        bands=self._bands(i)
        size,phase=bands[0][1:]
        start=i*self.width
        stop=start+self.width
        last=i+1==self.T and self.tail is None

        def event(k,back):
            order=self.T-1-k if not back else self.T-f+k-f
            base=start+(2*order+1)*p
            done=self._rank(k)<i or (back and k==f)
            pos=self._final(k) if done else self._initial(k)
            v=phase-(self._shift(f) if back else 0)
            shift=self._shift(f) if not back and k==f else 0
            x=base+pos%b
            x+=b*((v-shift-x)*pow(b,-1,a)%a)
            return x,x+shift

        if j<self.T:
            y=self._elevation(j)
            n=self.alpha if self._group(j)[0] else self.gamma
            q=self._initial(j) if self._rank(j)>=i else self._final(j)
            shift=self._shift(j) if j==f else 0
            x0,x3=start+q,stop+q+shift
            if j<f:
                return _grid(x0,y,b,a,x3,n)
            # Nonmoving groups already corrected cross the packet twice too.
            x1,x2=event(j,False),event(j,True)
            if r==0:
                return _grid(x0,y,b,a,x1[0],n)
            if r==1:
                return _grid(x1[1],y+b*size,b,a,x2[0],n)
            return _grid(x2[1],y,b,a,x3,n)

        l,count,w=bands[j-self.T]
        x0=start+w%a
        q=w-(self._shift(f) if not l else 0)
        x3=t.W-(t.W-q)%a if last else stop+q%a
        if l:
            return _grid(x0,t.U+l*b,a,b,x3,count)
        steps=self.T-f
        def action(u):
            return event(self.T-1-u if u<steps else f+u-steps,u>=steps)
        x1=action(r-1)[0] if r else x0
        x2=action(r)[1] if r<2*steps else x3
        y=self._elevation(self.T-min(r,2*steps-r))
        return _grid(x1,y,a,b,x2,count)

    def _part(self,i):
        _index(i,self.frames)
        if self.plan.method=="grids":
            return "grids",0
        if i<=self.h:
            return "open",i
        i-=self.h+1
        if self.plan.method=="sweep":
            if not i:
                return "sweep",i
            i-=1
        else:
            if i<self.T:
                return "packet",i
            i-=self.T
        if i<self.h:
            return "close",i+1
        return ("tail" if self.tail else "finish"),i-self.h

    def parts(self,i):
        name,v=self._part(i)
        if name=="grids":
            return 3
        if name=="sweep":
            return self.T+1
        if name=="packet":
            return self.T+len(self._bands(v))
        if name=="tail":
            f=self.tail[1](v)
            return len(f.rows)+f.B
        return 1

    def runs(self,i,j):
        _index(j,self.parts(i))
        name,v=self._part(i)
        if name=="sweep":
            return 3 if j<self.T else 1
        if name=="packet":
            f=self._focus(v)
            return (3 if j>=f else 1) if j<self.T else (
                       2*(self.T-f)+1 if j==self.T else 1)
        if name=="tail":
            return self.tail[1](v).count(j)
        return 1

    def grid_at(self,i,j,r):
        """Return the grid at one indexed position, or None if it is empty."""
        _index(r,self.runs(i,j))
        name,v=self._part(i)
        t=self.t
        a,b=t.a,t.b
        if name=="grids":
            g=(_grid(0,0,b,a,t.Q*b,t.U//a),
               _grid(t.Q*b,0,a,b,t.Q*b+t.h*a,t.m),
               _grid(0,t.U,a,b,t.W-t.W%a,t.beta))[j]
        elif name=="open" or name=="close":
            g=self._gap(v,name=="open")
        elif name=="finish":
            g=_grid(self.T*self.width+t.D,0,b,a,t.W,t.U//a)
        elif name=="sweep":
            g=self._sweep(j,r)
        elif name=="packet":
            g=self._packet(v,j,r)
        else:
            x0=self.T*self.width+v*self.tail_width
            last=v+1==self.tail[0]
            g=self.tail[1](v).grid(a,b,x0,t.W if last else x0+self.tail_width,last,j,r)
        if t.flip and g is not None:
            g=Grid(g.y,g.x,g.h,g.w,g.rows,g.columns)
        return g


def _grid(x,y,w,h,end,n):
    if x==end or not n:
        return None
    if end<=x or (end-x)%w:
        raise ArithmeticError("nonintegral grid")
    return Grid(x,y,w,h,(end-x)//w,n)
