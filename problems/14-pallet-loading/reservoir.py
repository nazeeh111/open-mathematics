"""Short simultaneous commutator calculations for large boards.

stock_bounds uses a constant number of integer parameters. ReservoirPlan is
a diagnostic compiler for the theorem. It materializes the instructions,
with an explicit cap when the reserved columns are very short.
"""
from dataclasses import dataclass
from math import gcd, isqrt

from cyclic import footprint, normalized
from large import Plan, Step, comm, inverse, reduced, x, y, _signed

EXTENDED = 10**13


def _ceil(n,d):
    return (n+d-1)//d


@dataclass(frozen=True)
class Resource:
    """source = -1 for extra blank tiles, 0 or 1 for an existing rectangle."""
    source: int
    U: int
    V: int
    transpose: bool = False
    rotate_extra: bool = False

    def extra(self,a,b):
        return _ceil(82*a,b) if self.source<0 else 0

    def length(self,a):
        return 512*a.bit_length() + (4*_ceil(82*a,self.V) if self.source>=0 else 0)


def options(W,H,a,b):
    """Work in normalized coordinates with 2 <= a < b."""
    r,s,_ = _signed(W,H,b)
    h = (footprint(W,H,a,b)-r*s)//b
    for i,(u,v) in enumerate(((r,s),(b,h))):
        for flip in (False,True):
            if u//a*v>=82*a:
                yield Resource(i,u,v,i==0 and flip,i==1 and flip)
            u,v=v,u
    yield Resource(-1,_ceil(82*a,b)*a,b)


def stock_bounds(A,B,a,b,n):
    """(lower count, upper count, resource) on the logarithmic-area range.

    The first two bounds can coincide. No unexpanded plan is needed to check
    them. Outside the range return None, with no implication for feasibility.
    """
    W,H,a,b,_ = normalized(A,B,a,b,n)
    a,b = sorted((a,b))
    base = EXTENDED*a*b
    if a<2 or min(W,H)<base:
        return None
    maximum = (W*H-footprint(W,H,a,b))//(a*b)
    for spec in options(W,H,a,b):
        if W*H>=base*base*spec.length(a):
            return maximum-spec.extra(a,b),maximum,spec
    return None


def _conjugate(g,w):
    return g+w+inverse(g)


def _term(t):
    return comm(*t)


class _Arithmetic:
    """A bounded list of bare terms, with right multiplication by blank pairs."""
    def __init__(self,a,bottom,addpair):
        self.a=a
        self.addpair=addpair
        r,s=bottom
        self.terms=[(r,s),(1,0)]
        if r*s:
            self.addpair(r,s,(),())
            self.append(a-r,s)

    def _change(self,term,old,new,suffix):
        u,v=term
        c=(u if v>=0 else -u)%self.a
        if not c or not v%self.a:
            return
        z=() if v>=0 else y(v)+x(u)
        back=inverse(sum((_term(t) for t in suffix),()))
        self.addpair(self.a-c,abs(v),back+old+z+x(c),back+new+z)

    def _split(self,i,left):
        u,v=self.terms[i]
        right=u-left
        self.terms[i:i+1]=[(left,v),(right,v)]
        self._change(self.terms[i],x(right),(),self.terms[i+1:])

    def _merge(self,i):
        u,v=self.terms[i]
        w,h=self.terms[i+1]
        if u!=w:
            raise ArithmeticError("unequal widths")
        self._change((w,h),(),y(v),self.terms[i+2:])
        self.terms[i:i+2]=[(u,v+h)]

    def _swap(self,i):
        left,right=self.terms[i:i+2]
        self._change(left,inverse(_term(right)),(),self.terms[i+2:])
        self.terms[i:i+2]=[right,left]

    def _scale(self,i,m,z):
        w,v=self.terms[i]
        if w!=m*z or m*abs(v)>self.a:
            raise ArithmeticError("invalid scaling")
        self.terms.insert(i,(z,0))
        while m:
            if m%2:
                self._split(i+1,z)
                self._merge(i)
            m//=2
            if m:
                self._split(i+1,m*z)
                self._merge(i+1)
        if self.terms.pop(i+1)[0]:
            raise ArithmeticError("unfinished scaling")

    def append(self,X,h):
        a=self.a
        X,h=X%a,h%a
        if not X or not h:
            return
        # Euclidean remainders and denominators, including the final quotient.
        rprev,r=a,h
        u,v=0,1
        denominators=[1]
        qs=[]
        while r:
            q,t=divmod(rprev,r)
            qs.append(q)
            rprev,r=r,t
            u,v=v,u+q*v
            denominators.append(v)
        count=len(qs)
        d=[0]*(count+1)
        rest=X
        for i in range(count,-1,-1):
            d[i],rest=divmod(rest,denominators[i])
        xs=[0]*(count+2)
        xs[count]=d[count]
        for i in range(count-1,-1,-1):
            xs[i]=d[i]+qs[i]*xs[i+1]+xs[i+2]
        if xs[0]!=X:
            raise ArithmeticError("digit reconstruction")
        previous=self.terms[1][1]
        self.terms.extend([(X,h),(xs[1],-a)])
        for i,q in enumerate(qs):
            self._split(2,d[i])
            self._split(3,xs[i+2])
            self._scale(2,d[i],1)
            self._merge(1)
            self._scale(3,q,xs[i+1])
            self._merge(3)
            self._swap(2)
        if any(reduced(_term(t),a) for t in self.terms[2:]):
            raise ArithmeticError("Euclidean remainder")
        del self.terms[2:]
        if (self.terms[1][1]-previous-X*h)%a:
            raise ArithmeticError("accumulator residue")
        self.terms[1]=(1,self.terms[1][1]%a)


class ReservoirPlan(Plan):
    """Compile a resource into a bounded program for panel_replay.replay."""
    packet=10**11
    state_limit=512
    conjugator_limit=2048

    def __init__(self,W,H,a,b,spec=None,limit=10000):
        if not (W>=H>0 and 2<=a<b and gcd(a,b)==1):
            raise ValueError("expected W>=H>0 and normalized 2<=a<b")
        self.W,self.H,self.a,self.b=W,H,a,b
        choices=list(options(W,H,a,b))
        if spec is None:
            spec=choices[0]
        if spec not in choices:
            raise ValueError("invalid reservation")
        if _ceil(82*a,spec.V)>limit:
            raise ValueError("use the arithmetic bound for a long reservation")
        self.spec=spec
        j=spec.extra(a,b)
        k=footprint(W,H,a,b)
        self.k=k+j*a*b
        if spec.transpose:
            W,H=H,W
        self.first=x(W)+y(H)
        self.last=y(H)+x(W)
        r,s,self.sign=_signed(W,H,a)
        u,v,g=_signed(W,H,b)
        other=(b,(k-u*v)//b)
        if spec.rotate_extra:
            other=other[::-1]
        regions=[(u,v,g),(*other,())]
        if j:
            regions.append((j*a,b,()))
        # For each b-rectangle, two streams in order: the right input
        # followed by the body of width divisible by a.
        self.streams=[]
        for w,h,prefix in regions:
            cut=w-w%a
            self.streams.extend([
                reduced(_conjugate(prefix+x(cut),comm(w-cut,h)),b),
                reduced(_conjugate(prefix,comm(cut,h)),b)])
        self.active=(2 if j else spec.source)*2+1
        self.bsign=regions[self.active//2][2]
        self.spent=0
        self.pairs=0
        self.ar=reduced(comm(W,H),a)
        self.br=reduced(comm(W,H),b)
        self.steps=[]
        calc=_Arithmetic(a,(r,s),self._pair)
        for i,(w,h,prefix) in enumerate(regions[:2]):
            cut=w-w%a
            if cut<w and h:
                self._write(2*i,(),prefix+x(cut),w-cut,h)
                calc.append(w-cut,h)
            if cut and h and 2*i+1!=self.active:
                self._write(2*i+1,(),prefix,cut,h)
        if calc.terms[1][1] or self.spent>82*a or self.pairs>1+102*a.bit_length():
            raise ArithmeticError("arithmetic bound")
        col,h=divmod(self.spent,spec.V)
        left=spec.U-spec.U%a-col*a
        if h:
            left-=a
            self._write(self.active,(),self.bsign+x(left)+y(h),a,spec.V-h)
        if j:
            while left:
                left-=a
                self._write(self.active,(),x(left),a,b)
        elif left:
            self._write(self.active,(),self.bsign,left,spec.V)
        self.count=len(self.steps)
        if (any(self.streams) or self.ar or self.br or not self.count
                or self.count>spec.length(a)
                or sum(t.c*t.d for t in self.steps)!=self.k):
            raise ArithmeticError("unfinished factorization")
        if spec.transpose:
            self.first,self.last=x(self.W)+y(self.H),y(self.H)+x(self.W)

    def _write(self,i,g,f,c,d):
        a,b=self.a,self.b
        if not 0<c<a*b or not 0<d<a*b:
            raise ArithmeticError("gap dimensions")
        g=reduced(self.sign+g,a)
        part=_conjugate(f,comm(c,d))
        self.streams[i]=reduced(inverse(part)+self.streams[i],b)
        f=reduced(sum(self.streams[:i],())+f,b)
        self.ar=reduced(inverse(_conjugate(g,comm(c,d)))+self.ar,a)
        self.br=reduced(inverse(_conjugate(f,comm(c,d)))+self.br,b)
        before=self.steps[-1].after if self.steps else self.first
        after=self._lift(self.ar,self.br)+self.last
        step=Step(before,after,self._lift(g,f),c,d)
        if not step.valid(a,b,self.state_limit,self.conjugator_limit):
            raise ArithmeticError("invalid group step")
        self.steps.append(step)

    def _pair(self,first,v,g,h):
        a,b=self.a,self.b
        second=a-first
        if min(first,second,v)<=0:
            raise ArithmeticError("empty pair")
        self.pairs+=1
        s=0
        while s<v:
            col,base=divmod(self.spent,self.spec.V)
            left=self.spec.U//a*a-(col+1)*a
            if left<0:
                raise ArithmeticError("reservation depleted")
            d=min(v-s,self.spec.V-base)
            lead=self.bsign+x(left)+y(base)
            previous=_conjugate(h,comm(second,s))
            self._write(self.active,inverse(previous)+g+y(s),lead+x(second),first,d)
            self._write(self.active,h+y(s),lead,second,d)
            s+=d
            self.spent+=d

    @property
    def panels(self):
        base=EXTENDED*self.a*self.b
        l=min(isqrt(self.count-1)+1,self.H//base)
        if not l or self.W*self.H<self.count*base**2:
            raise ValueError("insufficient panel space")
        return l, ((self.count-1)//(l*l)+1) | 1

    def step(self,i,turned=False):
        if not 0<=i<self.count:
            raise IndexError(i)
        t=self.steps[i]
        if self.spec.transpose:
            t=t.reflect(transpose=True)
        return t.reflect() if turned else t
