"""Pallet layouts by pairing two ordered lists of rectangles.

classify(A,B,a,b,n) uses the original five positive integers and returns
True for a certified packing, False for an upper-bound exclusion, otherwise
None. certificate(A,B,a,b,n) provides .tile(i) in the original units for YES.

For normalized coprime 2 <= a < b, blueprint(W,H,a,b) constructs the
penultimate or rounded count. Use floor=True to request the last tile under
the large-remainder promise. compile_layout(plan) builds the grid boxes.
Depends on cyclic.py, equal_area.py and pumping.py from the problem folder.
"""
from dataclasses import dataclass
from math import gcd, isqrt
from bisect import bisect_right

from cyclic import Array, Grid
from equal_area import Rows, split_corner
from pumping import dyadic


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def ceil(x, d):
    return (x+d-1)//d


def floor_sum(n, a, c, f):
    ans = 0
    while n:
        p,c = divmod(c,a)
        q,f = divmod(f,a)
        ans += p * (n*(n-1)//2) + q*n
        n,f = divmod(n*c+f,a)
        a,c = c,a
    return ans


def basis(a, b, D):
    """Return the sign and the two columns (d,z_d),(e,z_e)."""
    k = isqrt(D)
    h = a//(k+1)
    c = pow(b,-1,a)

    def near(n):
        def below(t):
            return floor_sum(n,a,c,c)-floor_sum(n,a,c,c-t)
        return below(h+1) + n-below(a-h)

    lo,hi = 0,k
    while lo+1 < hi:
        mid = (lo+hi)//2
        if near(mid):
            hi = mid
        else:
            lo = mid
    x,z = hi,c*hi % a
    sign = -1
    if z>h:
        z = a-z
        sign = 1
    check(0<z<=h, "short vector")
    r = (x+sign*b*z)//a
    div = gcd(z,r)
    x,z,r = x//div,z//div,r//div
    # Extend (r,z) to a unimodular pair. pow(r,-1,1) is zero.
    z2 = pow(r,-1,z)
    r2 = (r*z2-1)//z
    x2 = a*r2-sign*b*z2
    if 13*a*x >= 8*D*z:
        t = -( (x2-1)//x )
        d,s,e,t = x,z,x2+t*x,z2+t*z
    else:
        n = (z2//z)+1
        d,s,e,t = n*x-x2,n*z-z2,x,z
    check(min(d,e,s,t)>0 and d*t-e*s==a and gcd(d,e)==1, "basis")
    check((d+sign*b*s)%a == (e+sign*b*t)%a == 0, "lattice")
    check(d*e<=D and 8*s*D<=13*a*d and d*t<=2*a, "basis size")
    return sign,(d,s),(e,t)


def comm(w,h):
    return ((0,w),(1,h),(0,-w),(1,-h))


def inv(g):
    return tuple((k,-v) for k,v in reversed(g))


def reduce_word(word,m):
    out = []
    for k,v in word:
        if out and out[-1][0]==k:
            v += out.pop()[1]
        if v%m:
            out.append((k,v%m))
    return out


@dataclass(eq=False)
class Piece:
    w: int
    h: int
    prefix: tuple = ()
    pair: int = -1
    neg: bool = False

    def term(self):
        g = self.prefix
        w,h = self.w,self.h
        if self.neg:
            g += ((0,w),(1,h))
            w,h = -w,-h
        # Normalize the prefix before lifting, without altering the cut tree.
        words = []
        for axis,v in g:
            if words and words[-1][0]==axis:
                v += words.pop()[1]
            if v:
                words.append((axis,v))
        return tuple(words),comm(w,h)


class List:
    def __init__(self):
        self.roots,self.parts = [],{}

    @property
    def pieces(self):
        stack = list(reversed(self.roots))
        out = []
        while stack:
            p = stack.pop()
            if p in self.parts:
                left,right = self.parts[p]
                stack.extend([right,left])
            else:
                out.append(p)
        return out

    def base(self,w,h,g=()):
        if w*h==0:
            return None
        p = Piece(w,h,g)
        self.roots.append(p)
        return p

    def cut(self,p,k,length):
        if length==0:
            return p,None
        old = (p.w,p.h)[k]
        check(0<length<=old and p.pair<0, "invalid cut")
        if length==old:
            return None,p
        r = old-length
        g = p.prefix+((k,r),)
        if k:
            rem,q = Piece(p.w,r,p.prefix), Piece(p.w,length,g)
        else:
            rem,q = Piece(r,p.h,p.prefix), Piece(length,p.h,g)
        check(p not in self.parts,"cut twice")
        self.parts[p] = (rem,q) if k else (q,rem)
        return rem,q

    def right(self,p,w):
        return self.cut(p,0,w)

    def top(self,p,h):
        return self.cut(p,1,h)


@dataclass
class Scaled:
    w: int
    h: int
    p: Piece


class Units:
    def __init__(self, owner, x, y):
        self.owner,self.x,self.y = owner,x,y

    def wrap(self,p):
        if p:
            check(p.w%self.x==p.h%self.y==0,"units")
            return Scaled(p.w//self.x,p.h//self.y,p)

    def right(self,s,w):
        return tuple(map(self.wrap,self.owner.right(s.p,w*self.x)))

    def top(self,s,h):
        return tuple(map(self.wrap,self.owner.top(s.p,h*self.y)))


def area(p):
    return p.w*p.h


class Dyadic:
    def __init__(self,owner,pieces,steps):
        self.owner = owner
        self.tails,self.packets = [],[]
        large = max(pieces,key=area)
        self.turn = large.w<large.h
        self.side = owner.top if self.turn else owner.right
        self.down = owner.right if self.turn else owner.top
        for p in pieces:
            first = p is large
            turn = first and self.turn
            cut = owner.top if turn else owner.right
            for _ in range(steps):
                if not p:
                    break
                p,q = cut(p,dyadic(p.h if turn else p.w))
                if first:
                    self.box = q
                    self.w,self.h = (q.h,q.w) if turn else (q.w,q.h)
                    first = False
                else:
                    self.packets.append((q,turn))
            if p:
                self.tails.append(p)

    def receive(self,other,n):
        del n
        check(8*sum(map(area,other.tails))<=self.w*self.h,"tail capacity")
        row = None
        for p in other.tails:
            size = area(p)
            if size<=self.w:
                if row is None or size > (row.h if self.turn else row.w):
                    if row:
                        self.packets.append((row,not self.turn))
                    self.box,row = self.down(self.box,1)
                row,q = self.side(row,size)
                yield p,q
            else:
                H = 1 << ((size-1)//self.w).bit_length()
                check(H*self.w>=size and 4*H<=self.w,"variable strip height")
                for r,h in split_corner(other.owner,p,self.w,H):
                    self.box,line = self.down(self.box,h)
                    line,q = self.side(line,area(r)//h)
                    yield r,q
                    if line:
                        self.packets.append((line,not self.turn))
        if row:
            self.packets.append((row,not self.turn))
        if self.box:
            self.packets.append((self.box,self.turn))

    def readers(self):
        rows = [Rows(self.owner,q,turn) for q,turn in self.packets]
        return iter(sorted(rows,key=lambda r:r.width,reverse=True))


def ordered_overlap(r,q):
    """Both endpoints of this interval are row boundaries on its narrower side."""
    if r.width>q.width:
        for t,u in ordered_overlap(q,r):
            yield u,t
        return
    amount = min(r.size,q.size)
    check(q.width%r.width==0 and r.left==r.width and not amount%r.width,
          "packet order")
    sent = 0
    for wide in q.pieces(amount):
        check(area(wide)%r.width==0,"whole narrow rows")
        sent += 1
        yield r.take(area(wide)),wide
    check(1<=sent<=3,"packet overlap")


def match(lists, groups, x, y):
    n = sum(map(len,groups))
    if not n:
        return
    check(min(map(len,groups))>0 and
          sum(map(area,groups[0]))==sum(map(area,groups[1])), "unbalanced")
    if n==2:
        yield groups[0][0],groups[1][0]
        return
    steps = (16*n-1).bit_length()
    pair = []
    for owner,pieces in zip(lists,groups):
        u = Units(owner,x,y)
        pair.append(Dyadic(u,list(map(u.wrap,pieces)),steps))
    a,b = pair
    for r,q in b.receive(a,n):
        yield r.p,q.p
    for r,q in a.receive(b,n):
        yield q.p,r.p
    left,right = a.readers(),b.readers()
    r,q = next(left,None),next(right,None)
    while r and q:
        for i,j in ordered_overlap(r,q):
            yield i.p,j.p
        if not r.size:
            r = next(left,None)
        if not q.size:
            q = next(right,None)
    check(not r and not q,"dyadic tails")


def residues(W,H,m):
    x,y = W%m,H%m
    if x*y <= (m-x)*(m-y):
        return x,y,()
    x,y = m-x,m-y
    return x,y,((1,-y),(0,-x))


def chunks(x, unit, limit):
    cap = limit//unit*unit
    check(cap>0,"cut capacity")
    while x>limit:
        yield cap
        x -= cap
    if x:
        yield x


def split(owner,p,k,unit,limit):
    for u in chunks((p.w,p.h)[k],unit,limit):
        p,q = owner.cut(p,k,u)
        yield q


class Reserve:
    """Parallel vertical and horizontal strips, with identical cuts on both sides."""
    def __init__(self,plan,blocks,width):
        self.plan = plan
        self.v,self.h = zip(*(owner.right(p,p.w-width)
                                for owner,p in zip(plan.lists,blocks)))
        self.width = blocks[0].w-width
        self.height = blocks[0].h
        self.count = [0,0]

    def box(self,k,w,h):
        self.count[k] += 1
        out = []
        remainders = []
        excess = []
        for owner,p in zip(self.plan.lists, self.h if k else self.v):
            r,t = owner.cut(p,k,(w,h)[k])
            q,b = owner.cut(t,1-k,(w,h)[1-k])
            remainders.append(r)
            excess.append(q)
            out.append(b)
        if k:
            self.h = remainders
        else:
            self.v = remainders
        self.plan.same(*excess)
        return out

    def close(self):
        self.plan.same(*self.v)
        self.plan.same(*self.h)


class Blueprint:
    def __init__(self,W,H,a,b,*,floor=False):
        if not all(type(t) is int and t>0 for t in (W,H,a,b)) or not 2<=a<b or gcd(a,b)!=1:
            raise ValueError("positive normalized lengths with coprime 2 <= a < b")
        self.W,self.H,self.a,self.b,self.P = W,H,a,b,a*b
        A,B = self.lists = List(),List()
        self.locals = []
        x,y,g = residues(W,H,a)
        u,v,f = residues(W,H,b)
        self.Da,self.Db,self.t = x*y,u*v,W*H%(a*b)
        lower = max(x*y,u*v)
        self.k = lower+(W*H-lower)%(a*b)
        if type(floor) is not bool:
            raise ValueError("floor must be boolean")
        if floor and (self.k!=self.t or 4*self.t<2*self.P+a*a):
            raise ValueError("floor construction requires the large-remainder promise")
        self.floor = floor
        self.K = self.t if floor else max(self.k,self.P+self.t)
        self.start,self.adjustment = "ordinary","none"
        self.tight = 0<self.t and x*y==u*v==self.t and max(u,v)<=a
        self.base = None
        self.coefficients = 0
        self.strips = (0,0)
        self.short = 70000 if self.tight else 2000000
        if self.tight:
            r,s = A.base(x,y,g),B.base(u,v,f)
            if a<144:
                self.simple([[r],[s]])
                self.same(A.base(a,b),B.base(a,b))
            else:
                bank = [A.base(a,b),B.base(a,b)]
                self.balance([[r],[s]],bank,basis(a,b,a//9))
        else:
            j = (self.K-u*v)//b
            if not floor:
                B.base(u,v,f)
                B.base(b,j)
                main = max(B.roots,key=area)
            elif 2*j>=a:
                self.start = "supplement"
                B.base(u,v,f)
                main = B.base(b,j)
            elif u>=v:
                self.start = "north"
                main = B.base(u,v+j,f)
                companion = B.base(b-u,j,f+((1,v),(0,u)))
            else:
                self.start = "east"
                companion = B.base(j,b-v,f+((0,u),(1,v)))
                main = B.base(u+j,v,f)
            bpieces = B.roots
            check(sum(map(area,bpieces))==self.K and 2*min(main.w,main.h)>=a,
                  "initial b-list")
            def tail(t):
                start = ceil(a,2)
                return start+(t-start)%a
            keep = [[tail(p.w),tail(p.h)] if p is main else [p.w%a,p.h%a]
                    for p in bpieces]
            if 4*sum(w*h for w,h in keep)<3*a*a:
                i = bpieces.index(main)
                if main.w>keep[i][0]:
                    keep[i][0] += a
                    self.adjustment = "width"
                elif main.h>keep[i][1]:
                    keep[i][1] += a
                    self.adjustment = "height"
                elif self.start in ("north","east"):
                    check(companion is not None and 6*j>a and 2*b>3*a,
                          "companion restoration")
                    row = keep[bpieces.index(companion)]
                    k = 0 if self.start=="north" else 1
                    check((companion.w,companion.h)[k]>=a,"companion dimension")
                    row[k] += a
                    check(6*min(row)>a and max(row)<2*a,"restored companion")
                    self.adjustment = "companion"
                else:
                    keep = [[p.w,p.h] for p in bpieces]
                    self.adjustment = "untrimmed"
            core = []
            for original,(w,h) in zip(bpieces,keep):
                p,q = B.right(original,original.w-w)
                if q:
                    self.same(A.base(q.w,q.h),q)
                if p:
                    p,q = B.top(p,p.h-h)
                    if q:
                        self.same(A.base(q.w,q.h),q)
                if p:
                    core.append(p)
                if original is main:
                    chosen = p
            S = sum(map(area,core))
            check(3*a*a<=4*S<=13*a*a and (S-x*y)%a==0,"residual area")
            extra = A.base(a,(S-x*y)//a)
            other = [p for p in [A.base(x,y,g),extra] if p]
            for axis in ("w","h"):
                size = sum(max(getattr(p,axis) for p in terms) for terms in (other,core))
                check(4*size<=19*a,"core dimension")
            if a<2888:
                self.simple([other,core])
            else:
                base = basis(a,b,a//76)
                rho = ceil(a,2)-base[1][0]*base[2][0]
                bank,groups = [],[]
                for owner,source,p in ((A,other,extra),(B,core,chosen)):
                    r,s = owner.top(p,rho)
                    t,z = owner.right(s,rho)
                    bank.append(z)
                    groups.append([part for part in source if part is not p]+[part for part in (r,t) if part])
                for pieces,width,height in zip(groups,(2514,5514),(4250,3500)):
                    check(1000*sum(p.w for p in pieces)<=width*a and
                          1000*sum(p.h for p in pieces)<=height*a,"side sums")
                self.balance(groups,bank,base)
        self.finish()

    def same(self,r,s):
        if not r:
            check(s is None,"one empty partner")
            return
        check((r.w,r.h)==(s.w,s.h),"unequal direct pair")
        self.add(r,s,None)

    def add(self,r,s,arr):
        check(r.pair==s.pair==-1 and area(r)==area(s),"bad pair")
        r.pair = s.pair = len(self.locals)
        self.locals.append((r,s,arr))

    def issue(self,p,q,i,j):
        if p.w==q.w and p.h==q.h:
            self.same(p,q)
            return
        a,b = self.a,self.b
        sign,ds,es = self.base
        def lengths(pair):
            d,z = pair
            return (d,b*z+d,b*z) if sign==1 else (d,b*z,b*z-d)
        x,N,E = lengths((ds,es)[i])
        y,M,F = lengths((ds,es)[j])
        r,s = (p,q) if sign==1 else (q,p)
        r.neg = True
        u,v,t,w = r.w//x,r.h//y,s.w//x,s.h//y
        g,h = gcd(u,t),gcd(v,w)
        arr = Array(u//g,t//g,g*N,g*E,h*M,h*F)
        check(arr.waste==area(p),"array waste")
        self.add(p,q,arr)

    def simple(self,groups):
        self.base = (1,(1,(-pow(self.b,-1,self.a))%self.a),None)
        self.coefficients = sum(map(len,groups))
        for p,q in match(self.lists,groups,1,1):
            self.issue(p,q,0,0)

    def balance(self,groups,blocks,base):
        a,b = self.a,self.b
        self.base = base
        _,(d,_),(e,_) = self.base
        L = d*e
        rho = blocks[0].w
        units = (d,e)
        cells = {(i,j):[[],[]] for i in (0,1) for j in (0,1)}
        def small(z):
            return (z*pow(e,-1,d)%d)*e
        negative_widths = sum(small(p.w)>p.w for parts in groups for p in parts)
        box = Reserve(self,blocks,(negative_widths+2 if self.tight else 17)*L)
        def emit(c,p,i,j):
            if not p:
                return
            check(p.w%units[i]==p.h%units[j]==0,"cell")
            owner = self.lists[c]
            cap = rho if not self.tight else max(a,b)
            for t in split(owner,p,0,units[i],cap):
                for u in split(owner,t,1,units[j],cap):
                    cells[i,j][c].append(u)
        def height(c,p,i):
            if not p:
                return
            owner = self.lists[c]
            t = small(p.h)
            if t<=p.h:
                r,q = owner.top(p,t)
                emit(c,r,i,0)
                emit(c,q,i,1)
            else:
                for q in split(owner,p,0,units[i],box.width):
                    both = box.box(1,q.w,t)
                    emit(c,both[c],i,1)
                    r,s = self.lists[1-c].top(both[1-c],q.h)
                    self.same(*((q,s) if c==0 else (s,q)))
                    emit(1-c,r,i,0)
        lam = mu = total = 0
        for c,group in enumerate(groups):
            owner = self.lists[c]
            for p in group:
                x,y = p.w,p.h
                v,w = small(x),small(y)
                sign = 1-2*c
                lam += sign*v*y
                mu += sign*x*w
                total += sign*v*w
                if v<=x:
                    r,q = owner.right(p,v)
                    height(c,r,0)
                    height(c,q,1)
                else:
                    for q in split(owner,p,1,d,box.height):
                        both = box.box(0,v,q.h)
                        height(c,both[c],1)
                        r,s = self.lists[1-c].right(both[1-c],x)
                        self.same(*((q,s) if c==0 else (s,q)))
                        height(1-c,r,0)
        check(lam%L==mu%L==total%L==0,"transfer divisibility")
        lam,mu,total = lam//L,mu//L,total//L
        A = small(lam) if lam>=0 else -small(-lam)
        B = total-A
        def transfer(k,t,i):
            if not t:
                return
            for z in chunks(abs(t),units[i],box.width if k else min(a,box.height)):
                ps = box.box(k,z,L) if k else box.box(k,L,z)
                for c,p in enumerate(ps):
                    target = int((c==1)==(t>0))
                    emit(c,p,i,target) if k else emit(c,p,target,i)
        transfer(0,A,1)
        transfer(1,B,1)
        transfer(0,lam-A,0)
        transfer(1,mu-B,0)
        box.close()
        self.strips = tuple(box.count)
        self.coefficients = sum(sum(map(len,parts)) for parts in cells.values())
        for (i,j),parts in cells.items():
            for p,q in match(self.lists,parts,units[i],units[j]):
                self.issue(p,q,i,j)

    def finish(self):
        W,H,a,b,P = self.W,self.H,self.a,self.b,self.P
        n = len(self.locals)
        self.depth = 0
        self.cost = [2*P,2*P]
        for c,m in enumerate((a,b)):
            ls = self.lists[c].pieces
            check(sorted(p.pair for p in ls)==list(range(n)), "pair bijection")
            word = []
            for p in ls:
                g,t = p.term()
                self.depth = max(self.depth,len(g))
                word.extend(g+t+inv(g))
                X,Y = self.dims(p.pair)
                check((X-t[0][1])%m==(Y-t[1][1])%m==0,"local residues")
            check(reduce_word(word,m)==reduce_word(comm(W,H),m),"word")
            check(sum(map(area,ls))==self.K, "loss")
        check(self.depth<=(11 if self.tight else 14),"depth")
        check(self.coefficients <= (22 if self.tight else 226), "coefficient bound")
        check(n <= (974 if self.tight else 11864), "pair bound")
        if self.tight:
            check(self.strips[0]<=4 and self.strips[1]<=9,"reserve")
        else:
            check(self.strips[0]<=17 and self.strips[1]<=36,"reserve")
        for i in range(n):
            for k,t in enumerate(self.dims(i)):
                self.cost[k] += t+(5*ceil(self.depth,2)+6)*P
        check(max(self.cost)<=self.short*P,"wall bound")

    def dims(self,i):
        p,q,arr = self.locals[i]
        return (arr.width,arr.height) if arr else (p.w,p.h)


blueprint = Blueprint


@dataclass(eq=False)
class Token:
    axis: int
    length: int
    mod: int


@dataclass
class Term:
    pre: list
    center: list
    post: list

    @property
    def word(self):
        return self.pre + self.center + self.post


class Layout:
    def __init__(self,plan):
        self.plan = plan
        self.boxes,self.counts = [],[]

    def put(self,x,y,box):
        if isinstance(box,Grid):
            w,h = box.w*box.columns,box.h*box.rows
            count = box.columns*box.rows
        else:
            w,h = box.width,box.height
            count = box.area_covered//self.plan.P
        check(0<=x<x+w<=self.plan.W and 0<=y<y+h<=self.plan.H,"outside")
        self.boxes.append((x,y,box))
        self.counts.append(count+(self.counts[-1] if self.counts else 0))

    def grid(self,x,y,W,H):
        if not W or not H:
            return
        a,b = self.plan.a,self.plan.b
        if W%a or H%b:
            a,b = b,a
        check(W%a==H%b==0,"grid lengths")
        self.put(x,y,Grid(0,0,a,b,W//a,H//b))

    def arm(self,k,x,y,l):
        a,b,P = self.plan.a,self.plan.b,self.plan.P
        v = a*(l*pow(a,-1,b)%b)
        check(v<=l,"arm length")
        if k==0:
            self.grid(x,y,v,P)
            self.grid(x+v,y,l-v,P)
        else:
            self.grid(x,y,P,v)
            self.grid(x,y+v,P,l-v)

    def local(self,x,y,i):
        P = self.plan.P
        w,h = self.plan.dims(i)
        self.arm(0,x,y,w+P)
        self.arm(1,x+w+P,y,h+P)
        self.arm(0,x+P,y+h+P,w+P)
        self.arm(1,x,y+P,h+P)
        arr = self.plan.locals[i][2]
        if arr:
            self.put(x+P,y+P,arr)

    def tile(self,i):
        if type(i) is not int or i<0 or not self.counts or i>=self.counts[-1]:
            raise IndexError("tile index")
        k = bisect_right(self.counts,i)
        x,y,g = self.boxes[k]
        if k:
            i -= self.counts[k-1]
        if isinstance(g,Array):
            n = g.R+g.T
            c,d = g.N*g.C//self.plan.P,g.D*g.M//self.plan.P
            count = n*g.T*c
            if i<count:
                t,i = divmod(i,c)
                j,z = divmod(t,g.T)
            else:
                t,i = divmod(i-count,d)
                j,z = divmod(t,g.R)
                z += g.T
            g = g.grid_at((z-j)%n,j,self.plan.a,self.plan.b)
        row,col = divmod(i,g.columns)
        return x+g.x+col*g.w,y+g.y+row*g.h,g.w,g.h


class Path:
    """The active path lies between two unspent and two spent margins."""
    def __init__(self,plan,layout,word,budget,reflect=False):
        self.plan,self.layout,self.P = plan,layout,plan.P
        self.word,self.reflect = word,reflect
        self.fresh = [0,0] if reflect else budget.copy()
        self.spent = budget[::-1] if reflect else [0,0]

    def at(self,i):
        v = [self.fresh[0],self.spent[1]]
        for t in self.word[:i]:
            v[t.axis] += t.length
        return v

    def direct(self,t,j):
        """Move one token to index j using only x y to y x, or collinear exchanges."""
        w = self.word
        i = w.index(t)
        if i==j:
            return
        r = 1 if i<j else -1
        v = self.at(i)
        for p in range(i,j,r):
            q = w[p+r]
            k = q.axis
            if r<0:
                v[k] -= q.length
            if k!=t.axis:
                check(t.axis==int(r<0),"backward direct move")
                dims = [t.length,q.length] if k else [q.length,t.length]
                if self.reflect:
                    self.layout.grid(*v[::-1],*dims[::-1])
                else:
                    self.layout.grid(*v,*dims)
            if r>0:
                v[k] += q.length
            w[p],w[p+r] = w[p+r],w[p]

    def draw(self,k,h,pos):
        check(h>0 and h%self.P==0 and self.fresh[k]>=h,"period supply")
        self.fresh[k] -= h
        t = Token(k,h,0)
        self.word.insert(len(self.word) if k else 0,t)
        self.direct(t,pos)
        return t

    def retire(self,t):
        k = t.axis
        check(t.length%self.P==0,"retiring a partial period")
        self.direct(t,0 if k else len(self.word)-1)
        self.word.pop(0 if k else -1)
        if k and self.fresh[0]:
            self.layout.grid(0,self.spent[1],self.fresh[0],t.length)
        if not k and self.fresh[1]:
            self.layout.grid(self.plan.W-self.spent[0]-t.length,
                             self.plan.H-self.fresh[1],t.length,self.fresh[1])
        self.spent[k] += t.length

    def carry(self,t,j):
        i = self.word.index(t)
        k,h,w = t.axis,t.length,self.word
        if i==j or k==int(j<i):
            self.direct(t,j)
            return
        # Move y right, or x left. Insert a period at the destination.
        check(h<=self.P,"single lifted power")
        period = self.draw(k,self.P,j+1 if k else j)
        at = w.index(period)
        rest = Token(k,self.P-h,t.mod)
        copy = Token(k,h,t.mod)
        w[at:at+1] = [rest,copy] if k else [copy,rest]
        if k:
            self.direct(rest,i+1)
            w[i:i+2] = [period]
        else:
            self.direct(rest,i+1)
            w[i+1:i+3] = [period]
        self.retire(period)
        w[w.index(copy)] = t
        check(w[j] is t,"transport destination")

    def move(self,block,j):
        if not block:
            return
        i = self.word.index(block[0])
        check(self.word[i:i+len(block)]==block,"noncontiguous block")
        indices = range(len(block)) if j<i else reversed(range(len(block)))
        for k in indices:
            self.carry(block[k],j+k)

    def reduce(self,active):
        w,P = self.word,self.P
        for m in self.plan.a,self.plan.b:
            chain = [t for t in w if t in active and t.mod==m]
            stack = []
            for t in chain:
                if t.length==0:
                    w.remove(t)
                elif t.length==P:
                    self.retire(t)
                elif stack and stack[-1].axis==t.axis:
                    u = stack.pop()
                    k = t.axis
                    if k:
                        self.direct(t,w.index(u)+1)
                    else:
                        self.direct(u,w.index(t)-1)
                    i = w.index(u)
                    check(w[i+1] is t,"merge positions")
                    q,r = divmod(t.length+u.length,P)
                    pieces = []
                    if r:
                        stack.append(Token(k,r,m))
                        pieces.append(stack[-1])
                    if q:
                        part = Token(k,P,0)
                        pieces.append(part)
                    w[i:i+2] = pieces
                    if q:
                        self.retire(part)
                else:
                    stack.append(t)
            if not self.reflect:
                check(not stack,"remaining projected terms")

    def sort(self):
        """Only used on a constant size word after the projected reductions."""
        for i,t in enumerate([t for t in self.word if t.axis]):
            self.direct(t,i)
        W,H = self.plan.W,self.plan.H
        target = (H,W) if self.reflect else (W,H)
        for k in (0,1):
            check(sum(t.length for t in self.word if t.axis==k)
                  +self.fresh[k]+self.spent[k]==target[k],"endpoint")

    def paired(self,A,B,i):
        w = self.word
        self.move(A.word,w.index(B.word[0])-len(A.word))
        x,y,_,_ = A.center
        u,v,_,_ = B.center
        self.move(B.pre,w.index(x))
        if A.post:
            self.move(A.post,w.index(A.post[0])+4)
        self.carry(u,w.index(x)+1)
        self.carry(v,w.index(y)+1)
        p = w.index(x)
        check(w[p:p+4]==[x,u,y,v],"local positive powers")
        X,Y = self.plan.dims(i)
        dx = self.draw(0,X+2*self.P-x.length-u.length,p)
        dy = self.draw(1,Y+2*self.P-y.length-v.length,p+5)
        self.layout.local(*self.at(p),i)
        w[p:p+6] = [dy,y,v,x,u,dx]
        self.retire(dx)
        self.retire(dy)
        self.reduce(set(A.word+B.word))

    def finish(self):
        for k,v in enumerate(self.fresh):
            if v:
                self.word.insert(len(self.word) if k else 0,Token(k,v,0))
        self.fresh = [0,0]
        self.sort()


def compile_layout(plan):
    """Construct every physical grid or array. No loop over a tile count."""
    out = Layout(plan)
    a,b,P = plan.a,plan.b,plan.P
    def lift(m,word):
        r = P//m
        z = pow(r,-1,m)
        return [Token(k,r*(v*z%m or m),m) for k,v in word]
    terms = []
    path = []
    for m,ls in zip((a,b),plan.lists):
        role = {}
        for p in ls.pieces:
            g,t = p.term()
            pre,positive = lift(m,g),lift(m,t[:2])
            inverse = lambda t: Token(t.axis,P-t.length,t.mod)
            role[p.pair] = Term(pre,positive+list(map(inverse,positive)),
                                list(map(inverse,reversed(pre))))
            path.extend(role[p.pair].word)
        terms.append(role)
    for k,t in ((1,plan.H),(0,plan.W)):
        for m in (a,b):
            path.extend(lift(m,[(k,t)]))
    budget = [plan.W,plan.H]
    for t in path:
        budget[t.axis] -= t.length
    if min(budget)<0:
        raise ValueError("walls too small for these lists")
    check(budget[0]%P==budget[1]%P==0,"initial displacement")
    reverse = [Token(1-t.axis,t.length,t.mod) for t in path]
    se = Path(plan,out,reverse,budget,True)
    se.reduce(set(reverse))
    se.sort()
    nw = Path(plan,out,path,budget)
    for i in reversed(terms[0]):
        nw.paired(terms[0][i],terms[1][i],i)
    check(len(path)==4,"suffix")
    out.requirements = (plan.W-nw.fresh[0],plan.H-nw.fresh[1])
    check(all(x<=y for x,y in zip(out.requirements,plan.cost)), "ledger")
    nw.finish()
    check(out.counts[-1]*P==plan.W*plan.H-plan.K,"physical area")
    return out


def layout(W,H,a,b,*,floor=False):
    return compile_layout(blueprint(W,H,a,b,floor=floor))


@dataclass(frozen=True)
class Request:
    """Normalized instance, with the original scale retained for tile addresses."""
    W: int
    H: int
    a: int
    b: int
    n: int
    scale: int

    @property
    def P(self):
        return self.a*self.b

    @property
    def floor(self):
        return self.n==self.W*self.H//self.P

    def classify(self):
        W,H,a,b,n = self.W,self.H,self.a,self.b,self.n
        N,t = divmod(W*H,a*b)
        if a==1 and min(W,H)<b:
            # Only the orientation parallel to the longer wall can fit.
            return n<=max((W//b)*H,(H//b)*W)
        x,y,_ = residues(W,H,a)
        u,v,_ = residues(W,H,b)
        if n*a*b+max(x*y,u*v)>W*H:
            return False
        if a==1:
            return True
        if min(W,H)>=2_000_000*a*b and (n<N or 4*t>=2*a*b+a*a):
            return True
        if (n<N and min(W,H)>=70_000*a*b and t>0 and
                x*y==u*v==t and max(u,v)<=a):
            return True
        return None

    def bars(self):
        """Elementary unit-side case, using at most six ordinary grids."""
        result = Layout(self)
        W,H,b = self.W,self.H,self.b
        r,s = W%b,H%b
        if min(W,H)<b or r+s<=b:
            result.grid(0,0,W-r,H)
            result.grid(W-r,0,r,H-s)
        else:
            X,Y = W-r-b,H-s-b
            result.grid(0,0,X,H)
            result.grid(X,0,b+r,Y)
            result.grid(X,Y,b,s)
            result.grid(X+b,Y,r,b)
            result.grid(X+r,Y+b,b,s)
            result.grid(X,Y+s,r,b)
        return result


def request(A,B,a,b,n):
    """Normalize lengths after checking the five original positive integers."""
    if not all(type(z) is int and z>0 for z in (A,B,a,b,n)):
        raise ValueError("five positive integers required")
    g = gcd(a,b)
    return Request(A//g,B//g,min(a,b)//g,max(a,b)//g,n,g)


def classify(A,B,a,b,n):
    """True for YES, False for NO, None for an undecided request."""
    return request(A,B,a,b,n).classify()


@dataclass
class Certificate:
    count: int
    scale: int
    normalized: Layout

    def tile(self,i):
        """Return the lower-left corner and two sizes, in original units."""
        if type(i) is not int or not 0<=i<self.count:
            raise IndexError("tile index outside requested count")
        return tuple(self.scale*v for v in self.normalized.tile(i))


def certificate(A,B,a,b,n):
    """Build a witness for a certified YES. Otherwise return None."""
    q = request(A,B,a,b,n)
    if q.classify() is not True:
        return None
    z = q.bars() if q.a==1 else layout(q.W,q.H,q.a,q.b,floor=q.floor)
    check(z.counts and z.counts[-1]>=n,"insufficient physical count")
    return Certificate(n,q.scale,z)


def main():
    from argparse import ArgumentParser
    parser = ArgumentParser(description="Test an original five-integer pallet request.")
    for key in ("A","B","a","b","n"):
        parser.add_argument(key,type=lambda v:int(v,0))
    parser.add_argument("--tile",type=lambda v:int(v,0),help="zero-based tile address")
    args = parser.parse_args()
    inputs = (args.A,args.B,args.a,args.b,args.n)
    try:
        result = classify(*inputs)
    except ValueError as exc:
        parser.error(str(exc))
    if args.tile is not None and not 0<=args.tile<args.n:
        parser.error("--tile must be between zero and n-1")
    print({True:"YES",False:"NO",None:"UNKNOWN"}[result])
    if result and args.tile is not None:
        print(*certificate(*inputs).tile(args.tile))


if __name__=="__main__":
    main()
