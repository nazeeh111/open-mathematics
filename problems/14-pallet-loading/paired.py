"""Ordered common dissection and a finite positive-path compiler.

This module is diagnostic. The binary decision in one_tile.py needs only
the proved size bound and never executes a long dissection. A caller can
supply collections of one or two integral rectangles to check the more
general constructive lemma, independently of a pallet instance.
"""
from dataclasses import dataclass
from math import gcd,isqrt

from cyclic import footprint
from large import Plan,Step,x,y,comm,inverse,_signed


def _extend(g,t):
    """Combine consecutive powers in an inherited prefix."""
    if g and t and g[-1][0]==t[0][0]:
        return g[:-1]+((g[-1][0],g[-1][1]+t[0][1]),)
    return g+t


@dataclass(frozen=True,eq=False)
class Part:
    parent: int
    left: int
    bottom: int
    w: int
    h: int
    prefix: tuple

    def term(self):
        return self.prefix+comm(self.w,self.h)+inverse(self.prefix)


class _List:
    """Product of remaining commutators in one projection, with actual locations."""
    def __init__(self,rects,sign):
        self.items=[Part(i,0,0,w,h,sign if i==0 else ())
                    for i,(w,h) in enumerate(rects) if w*h]
        self.maximum=len(self.items)
        self.depth=len(sign)
        self.original=tuple(self.items)

    def _put(self,p,first,second):
        i=self.items.index(p)
        self.items[i:i+1]=[first,second]
        self.depth=max(self.depth,len(first.prefix),len(second.prefix))
        self.maximum=max(self.maximum,len(self.items))
        if self.depth>64 or self.maximum>128:
            raise ArithmeticError("pending factor bound")
        return first,second

    def right(self,p,size):
        """Remove a strip on the right. Return (left remainder, right piece)."""
        if size==0:
            return p,None
        if not 0<size<=p.w:
            raise ArithmeticError("invalid horizontal cut")
        if p.w==size:
            return None,p
        w=p.w-size
        a=Part(p.parent,p.left,p.bottom,w,p.h,p.prefix)
        b=Part(p.parent,p.left+w,p.bottom,size,p.h,_extend(p.prefix,x(w)))
        self._put(p,b,a)
        return a,b

    def top(self,p,size):
        if size==0:
            return p,None
        if not 0<size<=p.h:
            raise ArithmeticError("invalid vertical cut")
        if p.h==size:
            return None,p
        h=p.h-size
        a=Part(p.parent,p.left,p.bottom,p.w,h,p.prefix)
        b=Part(p.parent,p.left,p.bottom+h,p.w,size,_extend(p.prefix,y(h)))
        return self._put(p,a,b)

    def global_word(self):
        return sum((t.term() for t in self.items),())

    def pop(self,t):
        i=self.items.index(t)
        prefix=sum((q.term() for q in self.items[:i]),())
        self.items.pop(i)
        return prefix+t.prefix

    def free_add(self,t):
        if t:
            self.free.append(t)

    def _columns(self,blocks,m):
        for r in blocks:
            while r:
                r,z=self.right(r,m)
                yield z

    def prepare(self,M,N,input_width):
        """Cut only the constantly many large regions, leave columns unopened."""
        self.free=[]
        self.boxes=[]
        self.small=[]
        self.tails=[]
        self.incomplete=None
        self.open_row=None
        main=max(self.items,key=lambda t:t.w*t.h)
        full=None
        for rect in self.original:
            body,tail=self.right(rect,rect.w%M)
            if tail:
                rest,stream=self.top(tail,tail.h//N*N)
                if stream:
                    self.tails.append(stream)
                if rest:
                    self.small.append(rest)
            if rect is main:
                full=body
            else:
                self.free_add(body)
        num=(input_width+M-1)//M
        rows=full.h//N
        cols,partial=divmod(num,rows)
        cells=[]
        if cols:
            full,s=self.right(full,cols*M)
            rest,s=self.top(s,rows*N)
            self.free_add(rest)
            cells.append(s)
        if partial:
            full,s=self.right(full,M)
            rest,s=self.top(s,partial*N)
            self.free_add(rest)
            cells.append(s)
        for _ in range(6):
            full,s=self.right(full,2*M)
            rest,top=self.top(s,N)
            self.boxes.append(top)
            self.free_add(rest)
        full,self.receiver=self.right(full,M)
        self.free_add(full)
        self.bank=self._columns(cells,M)
        self.bank_col=None

    def receive_strip(self,N):
        if not self.incomplete:
            if not self.bank_col:
                self.bank_col=next(self.bank)
            self.bank_col,self.incomplete=self.top(self.bank_col,N)

    def finish_bank(self):
        if self.incomplete:
            self.small.append(self.incomplete)
        if self.bank_col or next(self.bank,None) or len(self.small)>3:
            raise ArithmeticError("cell count")


class Matched:
    """A list of corresponding pieces in their order of issuance."""
    def __init__(self,A,B,*,signs=((),()),limit=20000,sink=None):
        def area(rs):
            if not 1<=len(rs)<=2 or not all(type(v) is int and v>=0 for r in rs for v in r):
                raise ValueError("one or two nonnegative integral rectangles per collection")
            return sum(u*v for u,v in rs)
        S=area(A)
        if not S or area(B)!=S:
            raise ValueError("a common positive area is required")
        self.S=S
        X=max(u for u,v in (*A,*B) if u*v)
        Y=max(v for u,v in (*A,*B) if u*v)
        M=max(1,S//(64*Y))
        N=max(1,S//(64*X))
        self.cell=(M,N)
        self.bound=(2000*X*Y)//S+100*Y.bit_length()+200
        if max(X//M,Y//N,Y.bit_length())>limit:
            raise ValueError("use arithmetic bounds for long dissections")
        self.limit=limit
        self.left,self.right=_List(A,signs[0]),_List(B,signs[1])
        self.pairs=[]
        self.sink=sink
        u,v=self.left,self.right
        if M==1 or N==1:
            u.free=list(u.items)
            v.free=list(v.items)
            self._align(1,M!=1)
        else:
            demand=lambda rs: sum((w%M)*(h//N) for w,h in rs)
            u.prepare(M,N,demand(B))
            v.prepare(M,N,demand(A))
            for source,other in [(u,v),(v,u)]:
                for stream in source.tails:
                    while stream:
                        stream,t=source.top(stream,N)
                        while t:
                            other.receive_strip(N)
                            size=min(t.w,other.incomplete.w)
                            t,f=source.right(t,size)
                            other.incomplete,g=other.right(other.incomplete,size)
                            self._send(source,f,g)
                other.finish_bank()
            for source,other in [(u,v),(v,u)]:
                for r in source.small:
                    self._convert(M,source,other,r)
            while u.boxes:
                self._send(u,u.boxes.pop(),v.boxes.pop())
            if u.open_row or v.open_row:
                self._send(u,u.open_row,v.open_row)
            u.free_add(u.receiver)
            v.free_add(v.receiver)
            self._align(M,False)
        if (u.items or v.items or sum(t.w*t.h for t,_ in self.pairs)!=S
                or len(self.pairs)>self.bound):
            raise ArithmeticError("incomplete dissection")

    def _send(self,source,f,g):
        if not f or not g or f.w!=g.w or f.h!=g.h:
            raise ArithmeticError("mismatched rectangles")
        if len(self.pairs)>=self.limit:
            raise ValueError("use arithmetic bounds for long dissections")
        if source is self.right:
            f,g=g,f
        a,b=self.left,self.right
        fa,fb=a.pop(f),b.pop(g)
        self.pairs.append((f,g))
        if self.sink:
            self.sink(fa,fb,f.w,f.h,a,b)

    def _align(self,M,flip):
        def axis(side):
            if flip:
                for r in side.free:
                    while r:
                        r,t=side.top(r,1)
                        yield t
            else:
                yield from side._columns(side.free,M)
        u,v=self.left,self.right
        U,V=axis(u),axis(v)
        f=g=None
        while True:
            f=f or next(U,None)
            g=g or next(V,None)
            if not f and not g:
                break
            if not f or not g:
                raise ArithmeticError("unequal balances")
            if flip:
                size=min(f.w,g.w)
                f,t=u.right(f,size)
                g,r=v.right(g,size)
            else:
                size=min(f.h,g.h)
                f,t=u.top(f,size)
                g,r=v.top(g,size)
            self._send(u,t,r)

    def _convert(self,M,u,v,r):
        left,right=u.boxes.pop(),v.boxes.pop()
        while r:
            q=r.h//2
            if r.h%2:
                r,t=u.top(r,1)
                while t:
                    if not v.open_row:
                        v.receiver,v.open_row=v.top(v.receiver,1)
                    size=min(t.w,v.open_row.w)
                    t,f=u.right(t,size)
                    v.open_row,g=v.right(v.open_row,size)
                    self._send(u,f,g)
            if not q:
                break
            width=r.w
            left,sl=u.top(left,q)
            right,sr=v.top(right,q)
            active,unused=u.right(sl,2*M-2*width)
            dest,unused2=v.right(sr,2*M-2*width)
            lo,hi=u.top(r,q)
            fa,fb=v.right(dest,width)
            self._send(u,lo,fa)
            self._send(u,hi,fb)
            self._send(u,unused,unused2)
            if 2*width>=M:
                active,t=u.right(active,M)
                bottom,v.receiver=v.top(v.receiver,v.receiver.h-q)
                self._send(u,t,bottom)
            r=active
        if left:
            self._send(u,left,right)


class PairPlan(Plan):
    """Translate an ordered dissection to the two projected boundary words."""
    state_limit=100000
    conjugator_limit=400000
    packet=10**15
    scale=10**17

    def __init__(self,W,H,a,b,k=None,limit=20000):
        if not (W>=H>0 and 2<=a<b and gcd(a,b)==1):
            raise ValueError("expected W>=H, normalized 2<=a<b")
        self.W,self.H,self.a,self.b=W,H,a,b
        low=footprint(W,H,a,b)
        if k is None:
            k=low
        if type(k) is not int or k<=0 or k<low or (k-low)%(a*b):
            raise ValueError("wrong waste")
        self.k=k
        r,s,_=_signed(W,H,b)
        self.transpose=r<s
        if self.transpose:
            W,H=H,W
        self.first,self.last=x(W)+y(H),y(H)+x(W)
        self.steps=[]

        def rects(m):
            r,s,g=_signed(W,H,m)
            return ((r,s),(m,(k-r*s)//m)),g
        A,ga=rects(a)
        B,gb=rects(b)
        self.cuts=Matched(A,B,signs=(ga,gb),sink=self._issue,limit=limit)
        self.count=len(self.steps)
        if self.steps[-1].after!=self.last:
            raise ArithmeticError("terminal word")

    def _issue(self,g,h,c,d,left,right):
        after=self._lift(left.global_word(),right.global_word())+self.last
        before=self.steps[-1].after if self.steps else self.first
        t=Step(before,after,self._lift(g,h),c,d)
        if not t.valid(self.a,self.b,self.state_limit,self.conjugator_limit):
            raise ArithmeticError("step outside the realization lemma")
        self.steps.append(t)

    @property
    def panels(self):
        base=self.scale*self.a*self.b
        l=min(isqrt(self.count-1)+1,self.H//base)
        if not l or self.W*self.H<self.count*base**2:
            raise ValueError("insufficient panel space")
        return l, ((self.count-1)//(l*l)+1) | 1

    def step(self,i,turned=False):
        if not 0<=i<self.count:
            raise IndexError(i)
        t=self.steps[i]
        if self.transpose:
            t=t.reflect(transpose=True)
        return t.reflect() if turned else t
