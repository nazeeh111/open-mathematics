"""Binary tiling of orthogonal masks by one integer rectangle.

A Mask(xs, columns) lists x cuts and, in each open slab, the ordered
nonempty vertical intervals (bottom, top). Intervals in one slab must
be strictly separated. A Plan is a tuple of grids (x,y,width,height,w,h)
with total grid dimensions followed by the two tile dimensions.

solve(mask,a,b) returns a Plan, None for a proved impossibility or
raises OutsideRange if the one-cycle or width hypotheses are missing.
A positive result is checked independently. solve(..., try_short=True)
also tries shorter widths. A failure to schedule then raises OutsideRange.
"""
from dataclasses import dataclass
from itertools import product
from math import gcd


class OutsideRange(ValueError):
    """The theorem gives no answer to this input."""


@dataclass(frozen=True)
class Mask:
    xs: tuple
    columns: tuple

    def __post_init__(self):
        if not isinstance(self.xs,tuple) or len(self.xs)<2:
            raise ValueError("at least two integral vertical lines")
        if not all(type(x) is int for x in self.xs):
            raise ValueError("nonintegral line")
        if not all(l<r for l,r in zip(self.xs,self.xs[1:])):
            raise ValueError("unordered lines")
        if not isinstance(self.columns,tuple) or len(self.columns)+1!=len(self.xs):
            raise ValueError("one tuple per slab")
        for col in self.columns:
            if not isinstance(col,tuple):
                raise ValueError("use tuples of intervals")
            top = None
            for l,r in col:
                if not (type(l) is type(r) is int and l<r and (top is None or top<l)):
                    raise ValueError("invalid or touching vertical intervals")
                top = r

    @property
    def area(self):
        return sum((r-l)*sum(t-s for s,t in col)
                   for l,r,col in zip(self.xs,self.xs[1:],self.columns))


def verify(mask,a,b,plan):
    """Verify rectangles, containment, disjointness and area directly."""
    if not isinstance(mask,Mask) or type(plan) is not tuple:
        return False
    if type(a) is not int or type(b) is not int or min(a,b)<1:
        return False
    area,rects = 0,[]
    for item in plan:
        if type(item) is not tuple or len(item)!=6 or any(type(v) is not int for v in item):
            return False
        x,y,W,H,w,h = item
        if (w,h) not in ((a,b),(b,a)) or W<1 or W%w or H<1 or H%h:
            return False
        if not mask.xs[0]<=x<x+W<=mask.xs[-1]:
            return False
        for l,r,col in zip(mask.xs,mask.xs[1:],mask.columns):
            if x<r and x+W>l and not any(i<=y and y+H<=j for i,j in col):
                return False
        if any(u<x+W and v>x and s<y+H and t>y for u,v,s,t in rects):
            return False
        rects.append((x,x+W,y,y+H))
        area += W*H
    return area==mask.area


@dataclass(frozen=True)
class _Portal:
    x: int
    low: int
    high: int
    left: int
    right: int


class _Graph:
    def __init__(self,mask):
        self.mask = mask
        bands,groups = [],[]
        for i,col in enumerate(mask.columns):
            groups.append(tuple(range(len(bands),len(bands)+len(col))))
            bands += [(i,l,r) for l,r in col]
        self.bands = bands
        self.sides = [[[],[]] for _ in bands]
        self.ports = []
        for k in range(1,len(groups)):
            for v in groups[k-1]:
                for u in groups[k]:
                    l = max(bands[u][1],bands[v][1])
                    h = min(bands[u][2],bands[v][2])
                    if l>=h:
                        continue
                    j = len(self.ports)
                    self.ports.append(_Portal(mask.xs[k],l,h,v,u))
                    self.sides[v][1].append(j)
                    self.sides[u][0].append(j)
        self.size = 1+len(self.ports)+len(bands)
        for v,(i,l,r) in enumerate(bands):
            for side in self.sides[v]:
                y = l
                for j in side:
                    self.size += self.ports[j].low>y
                    y = self.ports[j].high
                self.size += y<r
        self.components = []
        visited = set()
        for root in range(len(bands)):
            if root in visited:
                continue
            parent = {root:None}
            todo = [root]
            edges = set()
            for v in todo:
                visited.add(v)
                for side in self.sides[v]:
                    for j in side:
                        edges.add(j)
                        port = self.ports[j]
                        u = port.left+port.right-v
                        if u not in parent:
                            parent[u] = j
                            todo.append(u)
            chords = sorted(edges-set(parent.values()))
            self.components.append((todo,parent,chords))


def parameters(mask,a,b):
    """Return S, the sufficient width and cycle ranks per component."""
    _dimensions(a,b)
    g = _Graph(mask)
    return g.size,160*g.size*a*b,tuple(len(q) for t,d,q in g.components)


def _dimensions(a,b):
    if type(a) is not int or type(b) is not int or min(a,b)<1 or gcd(a,b)!=1:
        raise ValueError("use positive coprime tile lengths")


def _inverse(m,W):
    return tuple((r,m-n) for r,n in reversed(W))


def _join(m,*words):
    out = []
    for word in words:
        for r,n in word:
            if out and out[-1][0]==r:
                n += out.pop()[1]
            if n%m:
                out.append((r,n%m))
    return tuple(out)


def _cyclic(m,A):
    """A=T U T^{-1} with U cyclically reduced."""
    T = ()
    while len(A)>1 and A[0][0]==A[-1][0]:
        t = A[:1]
        T += t
        A = _join(m,A[1:],t)
    return T,A


# A symbolic occurrence is (sign,word). Nonzero signs stand for the
# variable g or its inverse. Zero encodes a literal group word.
def _reverse(m,expr):
    return tuple((-s,_inverse(m,W)) for s,W in reversed(expr))


def _compress(m,expr):
    out = []
    for s,W in expr:
        if s:
            out.append((s,()))
        elif W:
            if out and not out[-1][0]:
                W = _join(m,out.pop()[1],W)
            if W:
                out.append((0,W))
    return tuple(out)


def _evaluate(m,expr,G):
    return _join(m,*(W if not s else G if s>0 else _inverse(m,G) for s,W in expr))


class _Projection:
    def __init__(self,graph,component,t,m):
        self.graph,self.component = graph,component
        self.t,self.m,self.inv = t,m,pow(t,-1,m)
        self.words = {}
        todo,parent,chords = component
        if len(chords)>1:
            raise OutsideRange("component with more than one independent cycle")
        self.chord = chords[0] if chords else None
        if chords:
            self.words[chords[0]] = ((1,()),)
        for v in reversed(todo):
            i,l,h = graph.bands[v]
            eq = []
            for side,ports in enumerate(graph.sides[v]):
                x = graph.mask.xs[i+side]
                y = l
                entries = []
                for j in ports:
                    p = graph.ports[j]
                    entries.append((0,self.wall(x,p.low-y)))
                    entries.extend(((2,()),) if j==parent[v] else self.words[j])
                    y = p.high
                entries.append((0,self.wall(x,h-y)))
                eq.extend(_reverse(m,entries) if side else entries)
            j = parent[v]
            if j is None:
                self.root = _compress(m,eq)
            else:
                k = next(k for k,(s,w) in enumerate(eq) if abs(s)==2)
                rhs = eq[k+1:] + eq[:k]
                self.words[j] = _compress(m,_reverse(m,rhs) if eq[k][0]>0 else rhs)
        if not chords:
            return
        i = next(i for i,(s,w) in enumerate(self.root) if s<0)
        seq = self.root[i+1:]+self.root[:i]
        j = next(i for i,(s,w) in enumerate(seq) if s>0)
        self.U = _evaluate(m,seq[:j],())
        self.V = _inverse(m,_evaluate(m,seq[j+1:],()))
        assert self.charge(self.U)==self.charge(self.V)==0

    def charge(self,W):
        return sum(n for r,n in W)%self.m

    def wall(self,x,length):
        n = length*self.inv%self.m
        return ((x%self.m,n),) if n else ()

    def _free(self,charge):
        m = self.m
        if m==1:
            yield ()
            return
        # All full cancellations are prefixes and suffixes of known words.
        prefixes,suffixes = {()},{()}
        for expr in self.words.values():
            if not any(s for s,W in expr):
                continue
            if any(s<0 for s,W in expr):
                expr = _reverse(m,expr)
            j = next(i for i,(s,W) in enumerate(expr) if s>0)
            left = _inverse(m,_evaluate(m,expr[:j],()))
            right = _inverse(m,_evaluate(m,expr[j+1:],()))
            prefixes.update(left[:i] for i in range(1,len(left)+1))
            suffixes.update(right[-i:] for i in range(1,len(right)+1))
        mask = self.graph.mask
        phases = sorted({0}|{x%m for x in mask.xs})
        ys = {0}|{y%m for c in mask.columns for pair in c for y in pair}
        powers = sorted({(y-z)*self.inv%m for y in ys for z in ys}-{0})
        letters = [()]+[((r,n),) for r in phases for n in powers]
        for P,Q in product(sorted(prefixes,key=len),sorted(suffixes,key=len)):
            rem = (charge-self.charge(P)-self.charge(Q))%m
            for X,Y in product(letters,repeat=2):
                mid = (rem-self.charge(X)-self.charge(Y))%m
                yield _join(m,P,X,((0,mid),),Y,Q)

    def _cycle(self,charge):
        m = self.m
        if not self.U or not self.V:
            if not self.U and not self.V:
                yield from self._free(charge)
            return
        R,U = _cyclic(m,self.U)
        T,V = _cyclic(m,self.V)
        if len(U)!=len(V):
            return
        if len(U)<2:
            raise ArithmeticError("nontrivial loop of zero charge has one letter")
        for period in (U,_inverse(m,U)):
            H = ()
            for i in range(5*self.graph.size+7):
                if _join(m,U,H)==_join(m,H,V):
                    yield _join(m,R,H,_inverse(m,T))
                H += period[i%len(period):i%len(period)+1]

    def candidates(self):
        if self.chord is None:
            if self.root:
                return
            guesses = ((),)
            charge = 0
        else:
            p = self.graph.ports[self.chord]
            charge = (p.high-p.low)*self.inv%self.m
            guesses = self._cycle(charge)
        seen = set()
        for G in guesses:
            if G in seen or self.charge(G)!=charge:
                continue
            seen.add(G)
            if _evaluate(self.m,self.root,G):
                continue
            data = {}
            for j,expr in self.words.items():
                p = self.graph.ports[j]
                W = _evaluate(self.m,expr,G)
                if self.charge(W)!=(p.high-p.low)*self.inv%self.m:
                    break
                pref,core = _center(W,p.x,self.m)
                minimum = self.t*sum(n for r,n in core)
                if core and minimum+self.t*pref%self.m > p.high-p.low:
                    break
                data[j] = W
            else:
                yield data


def _fillable(n,a,b):
    return n >= a*(n*pow(a,-1,b)%b)


def _neutral(z,x,a,b):
    """Use at most two runs to tile height z with tiles ending at x."""
    u = z*pow(a,-1,b)%b
    v = (z-a*u)//b
    if min(z,v)<0:
        raise ArithmeticError("gap not fillable")
    return tuple(run for run in ((0,x%b,u),(1,x%a,v)) if run[2])


def _center(word,x,m):
    lo,hi = 0,len(word)
    if hi and word[0][0]==x%m:
        lo += 1
    if hi>lo and word[-1][0]==x%m:
        hi -= 1
    return (word[0][1] if lo else 0),word[lo:hi]


def _place(graph,component,a,b,A,B):
    """The active openings at one cut are processed from bottom to top."""
    end = {}
    plans = {}
    for j in sorted(A,key=lambda j:(graph.ports[j].x,graph.ports[j].low)):
        port = graph.ports[j]
        u,v,x = port.low,port.high,port.x
        i,P = _center(A[j],x,b)
        k,Q = _center(B[j],x,a)
        if not P and not Q:
            continue
        runs = tuple((kind,r,n) for kind,W in enumerate((P,Q)) for r,n in W)
        H = _height(runs,a,b)
        step = (b if P else 1)*(a if Q else 1)
        base = u+(a*i+b*k)%step
        final = (v-H-base)//step
        if final<0:
            return None
        walls = ((port.left,1),(port.right,0))

        def allowed(t):
            y = base+step*t
            return all(_fillable(y-end.get((w,side),graph.bands[w][1]),a,b)
                       for w,side in walls)

        if not allowed(final):
            return None
        lo,hi = -1,final
        while hi-lo>1:
            mid = (lo+hi)//2
            if allowed(mid):
                hi = mid
            else:
                lo = mid
        y = base+step*hi
        plans[j] = y,runs
        for key in walls:
            end[key] = y+H

    states = {}
    todo,_,_ = component
    for v in todo:
        i,s,t = graph.bands[v]
        for side,ports in enumerate(graph.sides[v]):
            x = graph.mask.xs[i+side]
            last = s
            state = ()
            for j in ports:
                if j in plans:
                    y,runs = plans[j]
                    state += _neutral(y-last,x,a,b)+runs
                    last = y+_height(runs,a,b)
            if not _fillable(t-last,a,b):
                return None
            state += _neutral(t-last,x,a,b)
            states[v,side] = state
    return states


def _height(word,a,b):
    return sum((b if kind else a)*n for kind,r,n in word)


def _rounds(word,a,b):
    """Parallel stable partition, then one pass on each projection.

    Changes are (unaffected prefix height, old runs, new runs, A-phase, B-phase).
    A change starts and ends on exactly the same vertical interval.
    """
    rounds = []
    while True:
        out,moves,y,j = [],[],0,0
        while j<len(word):
            if j+1<len(word) and word[j][0]==1 and word[j+1][0]==0:
                old = word[j:j+2]
                new = old[::-1]
                moves.append((y,old,new,new[0][1],old[0][1]))
                out.extend(new)
                j += 2
                y += _height(old,a,b)
            else:
                y += _height(word[j:j+1],a,b)
                out.append(word[j])
                j += 1
        if not moves:
            break
        rounds.append(moves)
        word = tuple(out)
    anchor = ()
    for kind,unit,order in ((0,a,b),(1,b,a)):
        rest = word[len(anchor):]
        todo = [t for t in rest if t[0]==kind]
        prefix = ()
        reserve = ()
        for current in todo:
            r,n = current[1:]
            merge = bool(prefix and prefix[-1][1]==r)
            head = prefix[:-1] if merge else prefix
            same = prefix[-1:] if merge else ()
            if merge:
                n += same[0][2]
            blocks,letters = divmod(n,order)
            amount = (reserve[0][2] if reserve else 0)+blocks*unit
            after = ((kind,r,letters),) if letters else ()
            opposite = ((1-kind,0,amount),) if amount else ()
            old,new = same+reserve+(current,),after+opposite
            if old!=new:
                y = _height(anchor+head,a,b)
                phases = (0,r) if kind else (r,0)
                rounds.append([(y,old,new,*phases)])
            prefix,reserve = head+after,opposite
        word = anchor+prefix+reserve+rest[len(todo):]
        anchor += prefix
    return rounds,word


def _connect(left,right,low,a,b,initial,final):
    """Construct grids whose first tile starts in [left,right)."""
    p = a*b
    early,canonical = _rounds(initial,a,b)
    late,target = _rounds(final,a,b)
    if canonical!=target:
        raise ArithmeticError("mismatched channel words")
    schedule = early+[
        [(y,Q,P,i,j) for y,P,Q,i,j in stage]
        for stage in reversed(late)]
    if len(schedule)>4*max(len(initial),len(final))+2:
        raise ArithmeticError("round limit")
    if len(schedule)*p>right-1-left:
        raise OutsideRange("this schedule requires a longer slab")
    grids = []

    def draw(word,y,l,r):
        for kind,phase,mult in word:
            w,h = (a,b) if kind else (b,a)
            x = l+(phase-l)%w
            if x<r:
                grids.append((x,low+y,((r-x+w-1)//w)*w,h*mult,w,h))
            y += h*mult

    current = initial
    start = left
    for stage in schedule:
        t,y,new = 0,0,()
        for base,P,Q,ra,rb in stage:
            while y<base:
                e = current[t:t+1]
                if not e:
                    raise ArithmeticError("event outside state")
                draw(e,y,start,start+p)
                new += e
                t += 1
                y += _height(e,a,b)
            if y!=base or current[t:t+len(P)]!=P or _height(P,a,b)!=_height(Q,a,b):
                raise ArithmeticError("misaligned round")
            phase = ra+b*((rb-ra)*pow(b,-1,a)%a)
            cut = start+1+(phase-start-1)%p
            draw(P,y,start,cut)
            draw(Q,y,cut,start+p)
            y += _height(P,a,b)
            t += len(P)
            new += Q
        draw(current[t:],y,start,start+p)
        current = new+current[t:]
        start += p
    if current!=final:
        raise ArithmeticError("incorrect final state")
    draw(current,0,start,right)
    return tuple(grids)


def solve(mask,a,b,*,try_short=False):
    """Return a verified tuple of grids or None. See the module docstring."""
    _dimensions(a,b)
    graph = _Graph(mask)
    if mask.area%(a*b):
        return None
    if not try_short and any(r-l<160*graph.size*a*b
                             for l,r,c in zip(mask.xs,mask.xs[1:],mask.columns) if c):
        raise OutsideRange("short slab")
    result = ()
    for component in graph.components:
        projA = _Projection(graph,component,a,b)
        projB = _Projection(graph,component,b,a)
        # Delay the larger collection when the other projected system fails.
        B_options = None
        incomplete = False
        found = False
        for A in projA.candidates():
            if B_options is None:
                B_options = tuple(projB.candidates())
            if not B_options:
                break
            for B in B_options:
                states = _place(graph,component,a,b,A,B)
                if states is None:
                    continue
                grids = ()
                try:
                    for v in component[0]:
                        i,y,t = graph.bands[v]
                        initial,final = states[v,0],states[v,1]
                        if max(len(initial),len(final))>36*graph.size:
                            raise ArithmeticError("run count above bound")
                        grids += _connect(mask.xs[i],mask.xs[i+1],y,a,b,initial,final)
                except OutsideRange:
                    incomplete = True
                    continue
                result += grids
                found = True
                break
            if found:
                break
        if not found:
            if incomplete:
                raise OutsideRange("no short schedule found at this width")
            return None
    if not verify(mask,a,b,result):
        raise ArithmeticError("invalid geometry")
    return result
