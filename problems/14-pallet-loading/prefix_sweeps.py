"""Prefix sweeps and repeated cuts. See prefix-sweeps.tex.
Use assess(A,B,a,b,n) for the original positive integers.
No loop traverses the repeated slabs, recursive children or tiles.
"""
from dataclasses import dataclass, replace
from math import gcd, isqrt
from below_area import Reader as NineGrids, certificate as below
from diagonal_packets import wall_count
from aligned_gaps import Ring
from short_strips import Strip, floors


def _must(test, message="invalid sweep parameters"):
    if not test:
        raise ValueError(message)


def _check(k,n):
    if type(k) is not int or not 0<=k<n:
        raise IndexError(k)


def _grid(x,y,u,v,cols,k):
    j,i=divmod(k,cols)
    return x+u*i,y+v*j,u,v


@dataclass
class Parameters:
    a: int
    b: int
    t: int
    eta: int
    theta: int
    p: int
    q: int

    def __post_init__(self):
        a,b,t,eta,theta=self.a,self.b,self.t,self.eta,self.theta
        _must(all(type(x) is int for x in (a,b,t,eta,theta,self.p,self.q)))
        _must(min(a,b)>=3 and gcd(a,b)==1 and 0<t<min(a,b))
        _must(abs(eta)==abs(theta)==1 and min(self.p,self.q)>=0)
        self.d=d=eta*theta
        self.U=U=theta*pow(b,-1,a)%a
        self.L=L=(b*U-theta)//a
        self.s=theta if 2*U<a else -theta
        self.m,self.r=divmod(t*L,b)
        self.small_turns=min(self.m,t-1-self.m)
        self.z=d*t*U%a
        self.W=a*((L if d>0 else b-L)+self.r+self.p*b)+eta
        self.Y=U+self.q*a+self.z
        self.H=b*self.Y-theta
        self.count=self.W*self.H//(a*b)

    def transpose(self):
        return Parameters(self.b,self.a,self.t,-self.theta,-self.eta,self.q,self.p)

    def permitted(self):
        """Necessary for the area count at any width in this progression."""
        if self.q==0:
            return self.d>0 and self.m==0
        if self.q>1 or self.z>=self.U-1:
            return True
        n,u,c = self.m+1,self.U,(-self.d*self.a)%self.U
        return floors(n,u,c,u-1-self.z)==floors(n,u,c,0)

    def need(self):
        """Sufficient width in periods for a permitted height."""
        _must(self.permitted(), "vacancy levels unavailable")
        k=max(1,self.q-1)
        m=self.m
        if self.d==1:
            return m+(max(0,m-self.q)+k-1)//k
        return m+1+m//k


class Sweep:
    def __init__(self,data):
        self.data=data
        self.count=data.count
        p=data.need()
        _must(p<=data.p, "width below the sufficient sweep threshold")
        q=min(data.m,data.q) if data.d>0 else data.q
        self.core=c=replace(data,p=p,q=q)
        self.initial=int(c.d<0)
        self.resets=c.m+1 if self.initial else c.m-q
        self.size=max(1,q-1)
        self.groups=(self.resets+self.size-1)//self.size
        self.extra=[]
        a,b=c.a,c.b

        def box(x,y,w,h,u,v):
            if w and h:
                _must(w>0 and h>0 and w%u==h%v==0)
                self.extra.append((x,y,u,v,w//u,w*h//(a*b)))

        if c.H<data.H:
            F=b*(c.eta*pow(b,-1,a)%a)
            box(0,c.H,F,data.H-c.H,b,a)
            box(F,c.H,c.W-F,data.H-c.H,a,b)
        if c.W<data.W:
            G=a*c.L
            box(c.W,0,data.W-c.W,G,b,a)
            box(c.W,G,data.W-c.W,data.H-G,a,b)
        last,x,y,_=self.prefix(self.groups)
        end=0 if self.initial else c.Y
        rem,excess=divmod(end-y,c.U)
        _must(rem>=0 and not excess)
        _must(c.a*(x+c.L*rem)+c.eta==c.W)
        _must(last+c.L*c.Y*rem==c.count)
        _must(c.count+sum(item[-1] for item in self.extra)==data.count)

    def prefix(self,j):
        c=self.core
        A=min(j*self.size,self.resets)
        w=self.initial*c.z
        y=(w-c.a*A)%c.U if j else w
        pos=j+(y-w+c.a*A)//c.U
        x=pos*c.L+(j+self.initial)*(c.b-c.L)
        count=x*c.Y-c.theta*(A+j+self.initial*(c.q+1))
        return count,x,y,pos

    def tile(self,index):
        _check(index,self.count)
        c=self.core
        if index>=c.count:
            index-=c.count
            for x,y,u,v,cols,num in self.extra:
                if index<num:
                    return _grid(x,y,u,v,cols,index)
                index-=num
            raise ArithmeticError("extra strips")
        a,b,U,L,Y=c.a,c.b,c.U,c.L,c.Y
        # Find the slab, without visiting its predecessors.
        if index<self.prefix(0)[0]:
            x,y,k=0,Y,c.q
        else:
            lo,hi=0,self.groups+1
            while hi-lo>1:
                mid=(lo+hi)//2
                if self.prefix(mid)[0]<=index:
                    lo=mid
                else:
                    hi=mid
            total,x,y,pos=self.prefix(lo)
            index-=total
            run=self.prefix(lo+1)[3]-pos if lo<self.groups else (Y-y)//U
            used=min(index//(L*Y),run)
            index-=used*L*Y
            x+=used*L
            y+=used*U
            k=0 if used<run else min(self.size,self.resets-lo*self.size)

        def point(level,i,v):
            return (a*x+c.theta*i+(c.eta-c.theta)//2,b*level-c.theta*v)

        width=b-L if k else L
        low=y-k*a-U if k else y
        high=y if k else y+U
        if index<width*low:
            return _grid(*point(0,1,0),a,b,width,index)
        index-=width*low
        cols=a-U if k else U
        if index<cols*(k*b+L):
            pair,local=divmod(index,cols*b)
            top=int(local>=cols*L)
            return _grid(*point(low+pair*a+top*U,int(k>0),top),b,a,
                         cols,local-top*cols*L)
        index-=cols*(k*b+L)
        return _grid(*point(high,0,1),a,b,width,index)


class Cut:
    """Descending negative moves. Every run consists of identical children."""
    def __init__(self,data,runs):
        self.data=c=data
        self.count=c.count
        a,b=c.a,c.b
        self.P=P=a*b
        self.F=b*(c.eta*pow(b,-1,a)%a)
        self.G=a*c.L
        self.runs=[]
        sx=sy=mass=self.steps=0
        for number,child in sorted(runs,key=lambda pair:-pair[1].data.p):
            z=child.data
            _must(number>=1 and (z.a,z.b,z.eta,z.theta)==(a,b,c.eta,-c.theta))
            _must(z.count==child.count and isinstance(child,(Sweep,Cut)))
            r=z.t*c.L%b
            dy=P*(z.q+1)+b*z.z
            _must(z.W==self.F+P*(z.p+1)-a*r and z.H==dy-self.G)
            sx+=number*r
            sy+=number*dy
            mass+=number*z.t
            self.steps+=number
            self.runs.append((number,child,a*r,dy))
        _must(mass==c.t and sx%b==c.r and sy%P==b*c.z)
        self.first=c.p-sx//b
        self.last=c.q-sy//P
        if self.first<self.runs[0][1].data.p+1 or self.last<0:
            raise ShortBudget("cut needs more periods")
        n,x,y,X,Y,_=self.prefix(self.steps)
        _must((n,X,Y)==(c.count,c.W,c.H))

    def prefix(self,j):
        """Capacity and corners of the last centre after j moves."""
        c=self.data
        X=self.F+self.P*self.first
        y=lost=0
        selected=None
        left=j
        width=X
        for number,child,dx,dy in self.runs:
            if left==0:
                break
            used=min(number,left)
            X+=used*dx
            y+=used*dy
            selected=child
            width=self.F+self.P*(child.data.p+1)
            lost+=used*child.data.t
            left-=used
        x=X-width
        Y=y+self.G+(self.P*self.last if j==self.steps else 0)
        area=x*c.H+width*Y-lost
        return area//self.P,x,y,X,Y,selected

    def tile(self,index):
        _check(index,self.count)
        a,b,H=self.data.a,self.data.b,self.data.H
        n,_,_,X,_,_=self.prefix(0)
        if index<n:
            return _grid(0,0,b,a,X//b,index)
        lo,hi=0,self.steps
        while hi-lo>1:
            mid=(lo+hi)//2
            if self.prefix(mid)[0]<=index:
                lo=mid
            else:
                hi=mid
        n,x,y,X,Y,_=self.prefix(lo)
        _,l,d,r,t,child=self.prefix(hi)
        index-=n
        for i,j,w,h,u,v in ((x,Y,l-x,H-Y,a,b),(X,0,r-X,d,a,b),(l,d,r-l,t-d,b,a)):
            amount=w*h//self.P
            if index<amount:
                return _grid(i,j,u,v,w//u,index)
            index-=amount
        x0,y0,u,v=child.tile(index)
        return l+x0,Y+y0,u,v


class ShortBudget(ValueError):
    """Rejection of a proposed split is not an obstruction to placement."""


def grouped(c,J,g):
    """The two possible part sizes share all their copies."""
    _must(1<=J<=c.t and g>=2)
    pre=int(c.theta==c.s)
    if min(c.p,c.q)<pre:
        raise ShortBudget("no sign change available")
    inner=replace(c,p=c.p-pre,q=c.q-pre,theta=-c.s)
    small,extra=divmod(c.t,J)
    runs=[]
    for count,part in ((J-extra,small),(extra,small+1)):
        if count:
            child=replace(c,t=part,theta=c.s,q=g)
            child=replace(child,p=child.need())
            runs.append((count,Sweep(child)))
    plan=Cut(inner,runs)
    return Cut(c,[(1,plan)]) if pre else plan


@dataclass
class Result:
    answer: object
    lower: int
    upper: int
    proof: str
    parameters: Parameters
    layout: object
    scale: int
    swapped: bool

    @property
    def optimum(self):
        return self.lower if self.lower==self.upper else None

    def tile(self,k):
        """Read any tile in the supplied lower-bound layout, from zero."""
        _check(k,self.lower)
        x,y,w,h=self.layout.tile(k)
        if self.swapped:
            x,y,w,h=y,x,h,w
        return tuple(self.scale*z for z in (x,y,w,h))


def charge(c):
    """Integer obstruction on the number of large-large boxes.

    Returns a necessary minimum, a volume upper bound, and the
    upper bound from the truncated rectangles (octagons).
    """
    _must(c.t<min(c.a,c.b)-1, "test both tie supports first")
    a,b,m=c.a,c.b,c.small_turns
    h,l=min(c.U,a-c.U),min(c.L,b-c.L)
    e,f=c.eta*c.s,c.theta*c.s
    neg=int(e<0)+int(f<0)
    x=(c.W-c.eta)//a-e*l
    y=c.Y-f*h
    required=max(0,m-e*(c.q+neg),m-f*(c.p+neg))
    return required,(x*y+c.t*l*h)//(a*b),x*y//(a*b-2*l*h)


def limit_boxes(c):
    """Two strip counts and the octagon/area tests for large-large boxes."""
    a,b,m=c.a,c.b,c.small_turns
    h,l=min(c.U,a-c.U),min(c.L,b-c.L)
    x=(c.W-c.eta)//a-c.s*c.eta*l
    y=c.Y-c.s*c.theta*h
    required,volume,octagons=charge(c)
    if x<b or y<a:
        return required,0
    vertical=(1+(x-b)//(b-l))*(y//a)
    horizontal=(1+(y-a)//(a-h))*(x//b)
    return required,min(volume,octagons,vertical,horizontal)


def separation_test(c):
    """Necessary separation / charged-area tests on the uncompressed board.

    Return a reason for exclusion, or None if the comparisons all pass.
    Integer arithmetic also covers the square-root and diamond tests.
    """
    lower,possible=limit_boxes(c)
    if lower>possible:
        return "separation of large rectangles"
    if lower==0:
        return None
    a,b,m=c.a,c.b,c.small_turns
    h,l=min(c.U,a-c.U),min(c.L,b-c.L)
    e,f=c.s*c.eta,c.s*c.theta
    x,y=(c.W-c.eta)//a-e*l,c.Y-f*h
    D=lower
    P,J,K=a*b,l*h,(b-2*l)*(a-2*h)
    r=min(1+(x-b)//(b-l),1+(y-a)//(a-h))
    paths=(D+r-1)//r
    if K>=J:
        needed=D*(P-J)+J+(paths-1)*min(J,K-J)
    else:
        v=max(isqrt(4*D-1)+1,2*paths)
        needed=2*D*(b-l)*(a-h)+K+v*(J-K)
    if x*y<needed:
        return "overlaps of enlarged rectangles"
    # Multiply the diamond inequality by 2(lh)^2.
    neg=int(e<0)+int(f<0)
    B=D-m+e*(c.q+neg)
    C=D-m+f*(c.p+neg)
    u,v=(b-l)*h,(a-h)*l
    if (2*(x*h+v-J)*(y*l+u-J) <
            (u+v)**2*D-2*v*(v-J)*B-2*u*(u-J)*C):
        return "diamond bound"
    # For the sharper wall test the physical list of large boxes is
    # unnecessary. The coefficient of D is positive in the inequality.
    wx=v-J if e==1 else 2*J
    wy=u-J if f==1 else 2*J
    caps=(int(e==-1)*(c.q+int(f==-1))*(v+J)**2+
          int(f==-1)*(c.p+int(e==-1))*(u+J)**2)
    if (2*(x*h-wx)*(y*l-wy)+caps <
            (u+v)**2*D-2*v*(v-J)*B-2*u*(u-J)*C):
        return "diamond bound at the walls"
    return None


def _area(c):
    """Return layout, proof label, transposition and proved exclusion flag."""
    _must(c.t<min(c.a,c.b)-1, "test both tie supports first")
    v=c.transpose()
    if not c.permitted() or not v.permitted():
        return None,"missing vacancy level or unique filling",False,True
    p,q=max(c.p,c.q),min(c.p,c.q)
    if c.small_turns+1>2*p*q+p+2*q+1:
        return None,"signed area bound",False,True
    reason=separation_test(c)
    if reason:
        return None,reason,False,True
    for t,z in enumerate((c,v)):
        if z.need()<=z.p:
            return Sweep(z),"prefix sweep",bool(t),False
        if z.theta!=z.s and z.q>=1:
            if z.p>=2*z.small_turns+2:
                return Strip.from_board(z.W,z.H,z.a,z.b),"short strip",bool(t),False
            if min(z.p,z.q)>=1:
                kid=replace(z,p=z.p-1,q=z.q-1,theta=z.s)
                if kid.permitted() and kid.need()<=kid.p:
                    return Cut(z,[(1,Sweep(kid))]),"one cut and a sweep",bool(t),False
    if q>=10:
        J=q//5
        if J<=c.t:
            for t,z in enumerate((c,v)):
                try:
                    return grouped(z,J,q//J-2),"repeated cuts and sweeps",bool(t),False
                except ShortBudget:
                    pass
    if q>=3 and p*q>=11*(c.small_turns+1):
        raise ArithmeticError("sufficient region was not realized")
    return None,"no construction or obstruction in this test",False,False


def assess(A,B,a,b,n):
    """Reject unsupported input with ValueError. None in answer means open here."""
    _must(all(type(v) is int and v>0 for v in (A,B,a,b,n)))
    g=gcd(a,b)
    W,H,u,v=A//g,B//g,a//g,b//g
    _must(min(u,v)>=3)
    N,t=divmod(W*H,u*v)
    _must(N>0 and 0<t<min(u,v), "outside the positive short remainder range")
    for x,y in ((u,v),(v,u)):
        if W%x in (1,x-1) and H%y in (1,y-1):
            break
    else:
        raise ValueError("unit residues not found")
    p,q=wall_count(W,x,y),wall_count(H,x,y)
    _must(min(p,q)>=0,"this reader requires fillable walls")
    c=Parameters(x,y,t,1 if W%x==1 else -1,1 if H%y==y-1 else -1,p,q)
    _must((c.W,c.H)==(W,H))
    if t==min(u,v)-1:
        # Try the aligned table before testing the crossed support.
        if c.eta!=c.theta or min(p,q)>=1:
            ring=Ring(A,B,a,b,N,*((t,1) if x<y else (1,t)))
            _must(ring.capacity==N)
            return Result(n<=N,N,N,"aligned ring at a tie",c,ring,1,False)
        if c.m==0:
            plan,proof,swapped,excluded=Sweep(c),"diagonal at a tie",False,False
        else:
            plan,proof,swapped,excluded=None,"both tie supports excluded",False,True
    else:
        plan,proof,swapped,excluded=_area(c)
    upper=N-int(excluded)
    if plan is not None:
        _must(plan.count==N and not excluded)
        return Result(n<=N,N,N,proof,c,plan,g,swapped)
    lower=0
    word=below(A,B,a,b)
    if word:
        plan=NineGrids(A,B,a,b,word)
        lower=plan.count
        _must(N-1<=lower<=upper)
        proof="nine-grid lower bound, "+proof
    if min(p,q)>=1 and lower<N-1:
        raise ArithmeticError("missing one-below layout")
    return Result(True if n<=lower else False if n>upper else None,
                  lower,upper,proof,c,plan,1,False)


if __name__=="__main__":
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    for key in ("A","B","a","b","n"):
        cli.add_argument(key,type=int)
    cli.add_argument("--index",type=int,help="zero-based tile in the requested layout")
    args=cli.parse_args()
    try:
        result=assess(args.A,args.B,args.a,args.b,args.n)
        print({True:"YES",False:"NO",None:"UNKNOWN"}[result.answer],
              "bounds",result.lower,result.upper,result.proof)
        if args.index is not None:
            _must(result.answer is True and 0<=args.index<args.n,"invalid index or no packing")
            print("x y width height",*result.tile(args.index))
    except ValueError as err:
        cli.error(str(err))
