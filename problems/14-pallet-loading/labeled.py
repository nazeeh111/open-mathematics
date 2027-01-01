"""Explicit-area labeled tiling for coprime transposed rectangles with a<b.

The boundary data are (fa,fb), one dictionary per group, keyed by every
boundary lattice vertex. Letters are pairs (axis,residue), axis 0 or 1.
Optional integer transport on oriented grid edges permits cyclic monodromy
in the smaller modulus. Transport is charged in unary.
"""
from collections import deque
from functools import lru_cache
from math import gcd
from stair_reader import H,V,DIRECTIONS,Boundary,append,boundary,height,points,difference


def need(ok,msg='invalid labeled tiling data'):
    if not ok:raise ValueError(msg)


def plus(g,h,m):
    for d,r in h:g=append(g,d,r,m)
    return g


def inverse(g,m):
    return tuple((d,m-r) for d,r in reversed(g))


def reduced(g,m):
    if type(g) is not tuple:return False
    last=None
    for pair in g:
        if type(pair) is not tuple or len(pair)!=2:return False
        d,r=pair
        if type(d)!=int or type(r)!=int or d not in (H,V) or d==last or not 0<r<m:return False
        last=d
    return True


def traverse(p,q):
    """Oriented unit steps on an axis-parallel segment."""
    x,y=p;u,v=q
    need(x==u or y==v)
    dx,dy=(u>x)-(u<x),(v>y)-(v<y)
    for _ in range(abs(u-x)+abs(v-y)):
        r=x+dx,y+dy
        yield (x,y),r
        x,y=r


def around(t):
    x,y,w,h=t
    return ((x,y),(x+w,y),(x+w,y+h),(x,y+h),(x,y))


def sides(tiles):
    adj={}
    for t in tiles:
        vs=around(t)
        for u,v in zip(vs,vs[1:]):
            for p,q in traverse(u,v):
                adj.setdefault(p,set()).add(q)
                adj.setdefault(q,set()).add(p)
    return adj


class Twist:
    """Transport is given on positively oriented unit edges. Missing entries are zero."""
    def __init__(self,a,q=(),coeff=None):
        need(reduced(q,a))
        self.a=a
        self.q=q
        self.c={} if coeff is None else dict(coeff)
        for ((x,y),(u,v)),n in self.c.items():
            need(all(type(z)==int for z in (x,y,u,v,n)))
            need((u-x,v-y) in ((1,0),(0,1)))
        self.bound=sum(abs(x) for x in self.c.values())
        self.cache={0:()}

    def cost(self,p,q):
        if not self.c:return 0
        return self.c.get((p,q),0)-self.c.get((q,p),0)

    def segment(self,p,q):
        if not self.c:return 0
        return sum(self.cost(i,j) for i,j in traverse(p,q))

    def power(self,n):
        if n not in self.cache:
            unit=self.q if n>=0 else inverse(self.q,self.a)
            g=()
            for _ in range(abs(n)):g=plus(g,unit,self.a)
            self.cache[n]=g
        return self.cache[n]

    def move(self,g,p,q):
        d=int(p[1]!=q[1])
        need(p[1-d]==q[1-d])
        return append(plus(self.power(self.segment(p,q)),g,self.a),d,q[d]-p[d],self.a)

    def transposed(self):
        return Twist(self.a,tuple((1-d,r) for d,r in self.q),
                    {((y,x),(v,u)):n for ((x,y),(u,v)),n in self.c.items()})

    def flat(self,F):
        for x,y in F:
            p=(x,y);q=(x+1,y);r=(x+1,y+1);s=(x,y+1)
            need(self.cost(p,q)+self.cost(q,r)+self.cost(r,s)+self.cost(s,p)==0,
                 'nonzero circulation on an occupied cell')


def extend(adj,given,m,tw=None):
    labels=dict(given)
    if not set(labels)<=set(adj):return None
    todo=list(labels)
    while todo:
        p=todo.pop()
        for q in adj[p]:
            d=int(q[1]!=p[1])
            z=tw.move(labels[p],p,q) if tw else append(labels[p],d,q[d]-p[d],m)
            if q in labels:
                if z!=labels[q]:return None
            else:
                labels[q]=z
                todo.append(q)
    return labels if len(labels)==len(adj) else None


class LabeledBoundary(Boundary):
    """Use the original stair geometry with prescribed labels on all boundary cycles."""
    def __init__(self,F,a,b,fa,fb,tw):
        self.a,self.b=a,b
        self.valid=False
        high={v:height(g) for v,g in fb.items()}
        C=self.maximum=max(high.values())
        self.flip=bool(C%2)
        if self.flip:
            def swap(f):
                return {(y,x):tuple((1-d,r) for d,r in g) for (x,y),g in f.items()}
            fa,fb=swap(fa),swap(fb)
            high={(y,x):h for (x,y),h in high.items()}
            F={(y,x) for x,y in F}
            tw=tw.transposed()
        self.F,self.fa,self.fb,self.tw=F,fa,fb,tw
        self.up,self.down=set(),set()
        for (x,y),h in high.items():
            if h!=C:continue
            l=x
            while high.get((l,y))==C:l-=1
            if (l,y) not in high or not l<x<l+b or (l+b,y) not in high:return
            if fb[l,y]!=fb[l+b,y]:return
            upper=all((z,y-1) in F and (z,y) not in F for z in range(l,l+b))
            lower=all((z,y) in F and (z,y-1) not in F for z in range(l,l+b))
            if not upper and not lower:return
            (self.up if upper else self.down).add((l,y))
        self.valid=bool(self.up or self.down)

    def fits(self,x,top,low,ga,gb):
        if not self.tw.c:return super().fits(x,top,low,ga,gb)
        a,b=self.a,self.b
        r=x+a*b
        if any(p not in self.F for p in points((x,low,a*b,top-low))):return False
        for (i,j),value in self.fa.items():
            if not (x<=i<=r and low<=j<=top):continue
            if x<i<r and low<j<top:return False
            ga1=self.tw.move(ga,(x,top),(x,j))
            if self.tw.move(ga1,(x,j),(i,j))!=value:return False
            if append(append(gb,V,j-top,b),H,i-x,b)!=self.fb[i,j]:return False
        return True

    def stair(self,topslot,i,bottomslot,j):
        if not self.tw.c:return super().stair(topslot,i,bottomslot,j)
        a,b=self.a,self.b
        u,y=topslot
        v,z=bottomslot
        x0=u-i*b
        xf=v-j*b
        if z>=y or (y-z)%b or self.fb[topslot]!=self.fb[bottomslot]:return
        g=self.tw.move(self.fa[topslot],topslot,(x0,y))
        target=self.tw.move(self.fa[bottomslot],bottomslot,(xf,z))
        inv=pow(b,-1,a)
        L=self.tw.bound
        for n in range(-L,L+1):
            word=difference(g,plus(self.tw.power(-n),target,a),a)
            if not word or word[0][0]!=V or word[-1][0]!=V:continue
            if b*sum((-r*inv)%a for d,r in word if d==V)!=y-z:continue
            cur={(x0,0):None}
            high=y; f=g
            for d,r in word:
                nxt={}
                if d==V:
                    k=(-r*inv)%a
                    low=high-k*b
                    for (x,w),tail in cur.items():
                        ga=plus(self.tw.power(w),f,a)
                        if self.fits(x,high,low,ga,self.fb[topslot]):
                            nw=w+self.tw.segment((x,high),(x,low))
                            if abs(nw)<=L:nxt[x,nw]=((x,low,k),tail)
                    high=low
                else:
                    k=(r*inv)%a
                    for (x,w),tail in cur.items():
                        for v0 in (k,k-a):
                            X=x+b*v0
                            nw=w+self.tw.segment((x,high),(X,high))
                            if abs(nw)<=L:nxt.setdefault((X,nw),tail)
                cur=nxt
                if not cur:break
                f=append(f,d,r,a)
            if (xf,n) in cur:
                tail=cur[xf,n]
                seq=[]
                while tail:
                    sec,tail=tail
                    seq.append(sec)
                return tuple(reversed(seq))


def solve(cells,a,b,labels,twist=None):
    """Return tiles with both labelings extending the data, or None if impossible.

    For a missing unit grid edge in the coefficient table the transport is zero.
    Label transport is f_a(v)=Q^c(u,v) f_a(u) step(u,v) and f_b is ordinary.
    Invalid input raises ValueError. A complete boundary assignment with inconsistent
    neighbor labels is a negative instance.
    """
    need(type(a)==type(b)==int and 2<=a<b and gcd(a,b)==1)
    F=set(cells)
    need(all(type(x)==type(y)==int for x,y in F))
    tw=Twist(a) if twist is None else twist
    need(type(tw) is Twist and tw.a==a)
    tw.flat(F)
    fa,fb=map(dict,labels)
    initial=boundary(F)
    need(set(fa)==set(fb)==set(initial),'one label per boundary vertex')
    for m,f in ((a,fa),(b,fb)):
        need(all(reduced(g,m) for g in f.values()),'noncanonical word')
    if len(F)%(a*b):return None
    if not F:return []
    original=F.copy()
    out=[]
    while F:
        graph=boundary(F)
        if extend(graph,fa,a,tw) is None or extend(graph,fb,b) is None:return None
        O=LabeledBoundary(F,a,b,fa,fb,tw)
        move=next(O.choices(),None)
        if not move:return None
        boxes=move[2]
        sk=sides(boxes)
        old=set(fa)&set(sk)
        if not old:return None
        for f,m,rule in ((fa,a,tw),(fb,b,None)):
            ext=extend(sk,{p:f[p] for p in old},m,rule)
            if ext is None:return None
            f.update(ext)
        for t in boxes:
            for p in points(t):
                if p not in F:return None
                F.remove(p)
            out.append(t)
        keep=boundary(F)
        if not set(keep)<=set(fa):return None
        fa,fb=({p:f[p] for p in keep} for f in (fa,fb))
    # Redundant end-to-end label checks, also covering pinches after removals.
    sk=sides(out)
    if extend(sk,labels[0],a,tw) is None or extend(sk,labels[1],b) is None:return None
    return out
