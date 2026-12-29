"""Indexed layouts for the separate note on sweeps and positive excess.

Arguments are in the stated wall order. Tile sides are sorted and lengths
are gcd-normalized. No wall compaction is performed. A missing plan or a
failed verification is inconclusive. A schedule is not a list of tiles.
"""
from dataclasses import dataclass
from cyclic import Grid, normalized
from interlaced_columns import _ceil, _data, _debt, _grid, _index, _missing


@dataclass(frozen=True)
class Certificate:
    method: str
    order: int
    count: int


def _problem(A,B,u,v):
    W,H,a,b,_=normalized(A,B,u,v,1)
    return _data(W,H,min(a,b),max(a,b),False)


def _start(t):
    """All exchanges of the two passes take place strictly before M."""
    return t.b+2*(t.q+t.n)*(t.a*t.b+t.a)


def _transition(t):
    p=t.a*t.b
    return _ceil(_start(t),p)*p


def _lengths(t):
    return max(t.k,t.z),min(t.k,t.z),t.q if t.k>=t.z else t.n


def _split_cost(t,J):
    K,S,first=_lengths(t)
    x=((t.q+t.n)*J+t.n)*t.b
    turn=(first*J+(t.n if t.k<t.z else 0))*t.b
    residual=S*((t.W-x)%t.a)+(K-S)*((t.W-turn)%t.a)+(t.beta-K)*(t.W%t.a)
    loss,rem=divmod(t.n*t.tau+residual-t.excess,t.a)
    if rem or loss<0:
        raise ArithmeticError("invalid terminal residues")
    return loss


def certificates(A,B,u,v):
    """Every returned certificate proves a sufficient count in this order."""
    t=_problem(A,B,u,v)
    if t is None:
        return ()
    T,a,b=t.q+t.n,t.a,t.b
    plans=[]
    J=-t.D*pow(b,-1,a)%a
    if t.Q>=T*J+t.n:
        plans.append(Certificate("split",0,t.upper-_split_cost(t,J)))
    # Each positive group after the first shares its stage with a negative
    # group directly below it. Sweep those pairs together on the way down.
    if (t.k>=t.z and t.q==t.n+1 and t.h>=t.n and t.L>=t.tau
            and t.n*t.tau>(t.n-1)*t.L and t.Q>=(T+1)*J+1):
        loss=(_debt(t)-t.excess)//a
        plans.append(Certificate("paired",1,t.upper-_missing(t,1)-loss))
    if not t.h or t.Q*b<_start(t):
        return tuple(plans)
    deficit,order=min((_missing(t,i),i) for i in (-1,1))
    loss=(_debt(t)-t.excess)//a
    plans.append(Certificate("passes",order,t.upper-deficit-loss))
    if (loss and t.excess and b//a>=a*t.beta and t.U//a>=b//a+a*t.beta
            and t.W>=_transition(t)+((2*a*t.beta+1)*(32*t.beta+40)+4)*a*b):
        plans.append(Certificate("closed",order,t.upper-deficit))
    return tuple(plans)


def verify(A,B,u,v,N,plan):
    normalized(A,B,u,v,N)
    return (type(plan) is Certificate and type(plan.method) is str
            and type(plan.order) is int and type(plan.count) is int
            and N<=plan.count and plan in certificates(A,B,u,v))


class Reader:
    """Use zero-based frame, part and run indices. Empty grids give None."""
    def __init__(self,A,B,u,v,plan):
        if not verify(A,B,u,v,1,plan):
            raise ValueError("no such certificate")
        self.t=t=_problem(A,B,u,v)
        self.plan=plan
        self.count=plan.count
        self.T=t.q+t.n
        self.K,self.S,self.first=_lengths(t)
        self.major=t.k>=t.z
        self.inverse=pow(t.b,-1,t.a)
        self.J=-t.D*self.inverse%t.a
        self.A=t.k*t.b+t.L
        self.B=t.z*t.b-t.tau
        self.frames=1
        self.tail=None
        self.split=plan.method=="split"
        self.paired=plan.method=="paired"
        self.s=0 if self.split else min(t.h,t.n)
        self.P=(t.h-self.s)*t.a
        self.Z=t.Q*t.b
        if plan.method=="closed":
            from arc_schedule import _walk
            self.Z=_transition(t)
            self.base=self.Z+2*t.a*t.b
            self.frame_width=(32*t.beta+40)*t.a*t.b
            self.turn=self._cut(self.Z+t.D,t.D,-t.delta*self.T)
            bands=((self.S,-t.delta*self.T),
                   (self.K-self.S,-t.delta*self.first),(t.beta-self.K,0))
            z=tuple(pair for pair in bands if pair[0])
            self.tail,_=_walk(z,t.W,t.a,t.b,t.U//t.a,0,t.W,t.excess,closed=True)
            self.frames+=self.tail[0]

    def _left(self,i):
        """Suffix counts before stage i. The terminal stage is empty."""
        t=self.t
        if not i:
            return t.q,t.n
        c,r=divmod(t.n,self.s)
        j=i-1
        extra=min(j,r) if self.plan.order==1 else max(0,j-self.s+r)
        n=t.n-c*j-extra
        return _ceil(n*t.tau,t.L),n

    def _group(self,l):
        """Positive type, stage, counts of earlier positive and negative groups."""
        t=self.t
        if self.split:
            p=min(l,t.q) if self.major else max(0,l-t.n)
            return (l<self.first)==self.major,0,p,l-p
        lo,hi=0,self.s+1
        while hi-lo>1:
            j=(lo+hi)//2
            if self.T-sum(self._left(j))<=l:
                lo=j
            else:
                hi=j
        q,n=self._left(lo)
        d=l-self.T+q+n
        neg=n-self._left(lo+1)[1]
        return d>=neg,lo,t.q-q+max(0,d-neg),t.n-n+min(d,neg)

    def _height(self,l):
        if l==self.T:
            return self.t.U
        _,_,q,n=self._group(l)
        return q*self.A+n*self.B

    def _cut(self,base,horizontal,vertical):
        a,b=self.t.a,self.t.b
        x=base+(horizontal-base)%b
        return x+b*((vertical-x)*self.inverse%a)

    def _event(self,l,back):
        """End of old horizontal runs and start of new ones at this exchange."""
        t=self.t
        active,i,q,n=self._group(l)
        major=active==self.major
        sigma=t.delta-(0 if active else t.a)
        shift=sigma if major!=back else 0
        before=(q if self.major else n) if not back else (
            self.T-(n if self.major else q)-int(not major))
        w=self.P+i*t.a+(sigma if back and major else 0)
        ordinal=2*self.T-1-l if back else l
        base=t.b+t.a-t.delta+ordinal*(t.a*t.b+t.a)
        x=self._cut(base,w,-before*t.delta-shift)
        return x,x+shift

    def _margin(self,i,opening):
        t=self.t
        q,n=self._left(i)
        if opening:
            w=t.a if i else self.P
            x=self.P+(i-1)*t.a if i else 0
            y=(0 if self.paired else self.K*t.b)+t.U-q*self.A-n*self.B
            count=q*t.k+n*t.z
        else:
            w=t.a
            x=self.Z+self.P+(i-1)*t.a+t.delta
            y=(self.K-self.S if self.paired else self.S)*t.b
            q,n=t.q-q,t.n-self._left(i+1)[1]
            count=q*t.k+n*t.z-max(0,_ceil(n*t.tau-q*t.L,t.b))
        return _grid(x,y,t.a,t.b,x+w,count)

    def _split_x(self,l):
        """Position of the l-th cut with x_0=0."""
        neg=max(0,l-self.first) if self.major else min(l,self.first)
        return (l*self.J+neg)*self.t.b

    def _straight(self,j):
        t=self.t
        a,b,K,S=t.a,t.b,self.K,self.S
        if j<3*self.T:
            l,r=divmod(j,3)
            x=self._split_x(l+1)
            y=self._height(l)
            positive=self._group(l)[0]
            size=(self.A if positive else self.B)//a
            shift=t.D-(0 if positive else b)
            active=K if l<self.first else S
            if r==0:
                return _grid(0,K*b+y,b,a,x,size)
            if r==1:
                return _grid(x+shift,(K-active)*b+y,b,a,t.W,size)
            return _grid(self._split_x(l),(K-active)*b+y,a,b,x+shift,active)
        x,y,count=((self._split_x(self.T),t.U+(K-S)*b,S),
                   (self._split_x(self.first),self._height(self.first),K-S),
                   (0,t.U+K*b,t.beta-K))[j-3*self.T]
        return _grid(x,y,a,b,t.W-(t.W-x)%a,count)

    def _pair(self,j):
        """First traverse the stages downwards, then the groups upwards."""
        t=self.t
        a,b,K,S=t.a,t.b,self.K,self.S
        if j<1+2*self.s:
            return self._margin(j if j<=self.s else j-self.s,j<=self.s)
        j-=1+2*self.s
        def down(i):
            return self.P+i*a+(t.q-i)*self.J*b
        def up(l):
            i=(l+1)//2
            # A_{i-1} and B_i both resume at the same horizontal cut.
            # The old B_i ends a - delta units later.
            return self.P+i*a+(t.q+i+int(l%2==0))*self.J*b+(0 if l%2 else t.delta)
        if j<4*self.T:
            l,r=divmod(j,4)
            i=(l+1)//2
            w=self.P+i*a
            first=down(i)
            second=up(l)
            y=self._height(l)
            size=(self.B if l%2 else self.A)//a
            shift=t.delta-(a if l%2 else 0)
            if r==0:
                return _grid(w,y,b,a,first,size)
            if r==1:
                return _grid(first+(0 if l%2 else t.delta),K*b+y,b,a,second,size)
            if r==2:
                return _grid(second+(shift if l%2 else 0),(K-S)*b+y,b,a,
                             self.Z+w+shift,size)
            prev=up(l-1) if l else down(0)
            return _grid(prev,(K-S)*b+y,a,b,second+(shift if l%2 else 0),S)
        j-=4*self.T
        if j<=self.s:
            prev=down(j+1) if j<self.s else 0
            return _grid(prev,self._height(2*j+1),a,b,down(j)+t.delta,K)
        x,y,count=((up(self.T-1),t.U+(K-S)*b,S),
                   (down(0),0,K-S),(0,t.U+K*b,t.beta-K))[j-self.s-1]
        return _grid(x,y,a,b,t.W-(t.W-x)%a,count)

    def _passes(self,j):
        t=self.t
        a,b,K,S=t.a,t.b,self.K,self.S
        if j<1+2*self.s:
            return self._margin(j if j<=self.s else j-self.s,j<=self.s)
        j-=1+2*self.s
        if j<5*self.T:
            l,r=divmod(j,5)
            first,second=self._event(l,False),self._event(l,True)
            positive,i,_,_=self._group(l)
            y=self._height(l)
            w=self.P+i*a
            shift=t.delta-(0 if positive else a)
            size=(self.A if positive else self.B)//a
            if r==0:
                return _grid(w,K*b+y,b,a,first[0],size)
            if r==1:
                return _grid(first[1],y,b,a,second[0],size)
            if r==2:
                return _grid(second[1],S*b+y,b,a,self.Z+w+shift,size)
            if r==3:
                prev=self._event(l-1,False)[0] if l else 0
                return _grid(prev,y,a,b,first[1],K)
            prev=(self._event(l+1,True)[0] if l+1<self.T else first[0])
            return _grid(prev,self._height(l+1),a,b,second[1],S)
        j-=5*self.T
        if j<3:
            x,y,count=((self._event(0,True)[0],0,S),
                       (self._event(self.T-1,False)[0],t.U+S*b,K-S),
                       (0,t.U+K*b,t.beta-K))[j]
            end=t.W-(t.W-x)%a
            if self.tail:
                end=self.turn if j==0 else self.base+x%a
            return _grid(x,y,a,b,end,count)
        if j==3:
            return _grid(self.Z+t.D,S*b,b,a,self.turn,t.U//a)
        if j==4:
            return _grid(self.turn,0,b,a,self.base+t.D,t.U//a)
        return _grid(self.turn,t.U,a,b,self.base+self.turn%a,S)

    def parts(self,i):
        _index(i,self.frames)
        if i:
            f=self.tail[1](i-1)
            return len(f.rows)+f.B
        if self.split:
            return 3*self.T+3
        if self.paired:
            return 4*self.T+3*self.s+5
        return 5*self.T+2*self.s+4+3*int(bool(self.tail))

    def runs(self,i,j):
        _index(j,self.parts(i))
        return self.tail[1](i-1).count(j) if i else 1

    def grid_at(self,i,j,r=0):
        _index(r,self.runs(i,j))
        if not i:
            if self.paired:
                return self._pair(j)
            return self._straight(j) if self.split else self._passes(j)
        start=self.base+(i-1)*self.frame_width
        last=i+1==self.frames
        stop=self.t.W if last else start+self.frame_width
        return self.tail[1](i-1).grid(self.t.a,self.t.b,start,stop,last,j,r)
