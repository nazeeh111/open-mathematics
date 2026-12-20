"""Indexed geometry of an arithmetic Circle certificate.

Each frame begins and ends with the horizontal rows below all vertical
bands. We need at most a constant number of phase groups at either end.
Access to one grid uses a constant number of integer operations, including
modular inverses. Only the optional expansion traverses the frame indices.
"""
from dataclasses import dataclass

from cyclic import Grid, verify_grids
from distant import _compact
from mixed_strip import SearchLimit
from turns import _bridge, _mixed, _unit_tail, circle, verify_circle


def _portion(end,start,size):
    return min(max(0,end-start),size)


def _cut(z,k):
    """First k entries of a short list of (multiplicity,phase) pairs."""
    for size,phase in z:
        length = min(k,size)
        if length:
            yield length,phase
        k -= length
    if k:
        raise ArithmeticError("band rank outside the phase list")


def _push(z,k,shift):
    """Move the first k vertical bands across one group."""
    out = []
    for size,phase in z:
        n = min(size,k)
        if n:
            out.append((n,phase-shift))
        if n<size:
            out.append((size-n,phase))
        k -= n
    if k:
        raise ArithmeticError("incomplete band shift")
    return tuple(out)


def _phase(z,j):
    for size,y in z:
        if j<size:
            return y
        j -= size
    raise IndexError(j)


class _Supply:
    """Assign signed group shifts by intersecting two interval partitions."""
    def __init__(self,z,W,a,P,N):
        self.z,self.W,self.a = z,W,a
        self.B = sum(v for v,_ in z)
        self.C,rem = divmod(P-N+self._sum(self.B),a)
        self.extra = 0
        x,y = self.prefix(self.B)
        if rem or x>P or P-x!=N-y:
            raise ArithmeticError("incorrect allocation totals")
        self.extra = P-x

    def _sum(self,j):
        return sum(n*((self.W-v)%self.a) for n,v in _cut(self.z,j))

    def prefix(self,j):
        if not j:
            return 0,0
        s,C,B,a = self.extra,self.C,self.B,self.a
        if C<=0:
            return s,s+self._sum(j)-a*C
        if C>=B:
            return s+a*(j+C-B)-self._sum(j),s
        length = min(j,C)
        x = self._sum(length)
        return s+a*length-x,s+self._sum(j)-x

    def at(self,j,P,N,shift):
        """Vertical phase before, shift, signed motion on earlier bands."""
        x,y = self.prefix(j)
        u,v = self.prefix(j+1)
        old = _phase(self.z,j)-_portion(P,x,u-x)+_portion(N,y,v-y)
        if shift>0:
            return old,_portion(P+shift,x,u-x)-_portion(P,x,u-x),_portion(x,P,shift)
        return old,_portion(N,y,v-y)-_portion(N-shift,y,v-y),-_portion(y,N,-shift)


@dataclass(frozen=True)
class _Frame:
    # An entry of each horizontal list is (number of rows, phase).
    z: tuple
    pre: tuple
    group: tuple
    post: tuple
    shift: int
    joint: int = 0      # joint exchange of this many leading bands
    fill: int = 0       # number of vertical rows inside an inserted gap
    supply: object = None
    plus: int = 0
    minus: int = 0
    floor: int = 0      # region reserved for a conversion

    stack: int = 1      # vertical tiles above one another in a moving band

    @property
    def B(self):
        return sum(n for n,_ in self.z)

    @property
    def rows(self):
        return (*self.pre,self.group,*self.post)

    @property
    def moving(self):
        return bool(self.joint or self.supply is not None)

    def mode(self,j):
        if self.supply is not None:
            return self.supply.at(j,self.plus,self.minus,self.shift)
        return _phase(self.z,j),self.shift if j<self.joint else 0,0

    def steps(self,h):
        """Number of upward swaps for a horizontal run."""
        if not self.moving or h<len(self.pre):
            return 0
        if h==len(self.pre) and self.joint:
            return 1
        return self.B

    def height(self,h):
        """Number of horizontal rows strictly below this group."""
        return sum(n for n,_ in self.rows[:h])

    def event(self,a,b,start,h,j,back):
        """Right and left edges of both runs in one adjacent swap."""
        moving = h==len(self.pre)
        ordinal = (len(self.rows)-1-h)*self.B+j
        base = 2*(1+len(self.post))*self.B
        if back:
            ordinal = base-1-ordinal
        lo = start+2*a*b*(ordinal+1)
        vb,step,prior = self.mode(j)
        ha = self.rows[h][1]
        if back:
            ha += self.shift if moving else 0
            vb -= step
        elif moving:
            ha += prior
        delta = step if moving and not back else 0
        end = lo+((ha-lo)%b)
        end += b*((vb-delta-end)*pow(b,-1,a)%a)
        return end,end+delta,end+delta,end

    def count(self,index):
        """Number of slots. Empty grids take a slot too."""
        n = len(self.rows)
        if index<n:
            return 2*self.steps(index)+1 if self.moving else 1+(index==len(self.pre))
        if index<n+self.B:
            j = index-n
            return 1+2*(len(self.post)+int(self.supply is not None or j<self.joint)) if self.moving else 1
        if index==n+self.B and self.fill:
            return 1
        raise IndexError(index)

    def grid(self,a,b,start,stop,last,index,run):
        if min(index,run)<0 or run>=self.count(index):
            raise IndexError((index,run))

        def end(width,phase):
            return stop-(stop-phase)%width if last else stop+phase%width

        rows = self.rows
        n = len(rows)
        if index<n:
            size,phase = rows[index]
            if not size:
                return None
            y = self.floor+a*self.height(index)
            l = start+phase%b
            selected = index==len(self.pre)
            z = self.shift if selected else 0
            r = end(b,phase+z)
            if self.moving:
                extent = self.steps(index)

                def at(t):
                    back = t>=extent
                    j = 2*extent-1-t if back else t
                    return self.event(a,b,start,index,j,back)

                y += min(run,2*extent-run)*b*self.stack*(self.joint if self.joint and selected else 1)
                if run:
                    l = at(run-1)[2]
                if run<2*extent:
                    r = at(run)[0]
            elif selected:
                # The gap starts at the initial phase of this group.
                if run:
                    l += z
                else:
                    r = l
            w,h = b,a
        elif index<n+self.B:
            j = index-n
            v,delta,_ = self.mode(j)
            size,w,h = self.stack,a,b
            y = self.floor+a*self.height(n)+j*b*self.stack
            l,r = start+v%a,end(a,v-delta)
            if self.moving:
                move = self.supply is not None or j<self.joint
                first = len(self.pre)+int(not move)
                down = list(range(n-1,first-1,-1))
                depth = min(run,2*len(down)-run)
                y -= a*sum(rows[q][0] for q in down[:depth])

                def at(t):
                    back = t>=len(down)
                    row = down[2*len(down)-1-t if back else t]
                    band = 0 if self.joint and row==len(self.pre) else j
                    return self.event(a,b,start,row,band,back)

                if run:
                    l = at(run-1)[3]
                if run<2*len(down):
                    r = at(run)[1]
        else:
            y = self.floor+a*self.height(len(self.pre))
            size,w,h = self.fill,a,b
            l = start+self.group[1]%b
            r = l+self.shift
        if r==l:
            return None
        if r<l or (r-l)%w or r>stop+max(a,b):
            raise ArithmeticError("invalid horizontal run")
        return Grid(l,y,w,h,(r-l)//w,size)

def _runs(*args):
    return tuple(arg for arg in args if arg[0])


def _walk(z,W,a,b,rows,m,w,advance,post=(),finish=True,closed=False):
    """Build a block with indexed moves and total signed displacement.

    A closed block always starts and ends at w. The two open walks finish
    at w+advance. Their total charges use m-1 and m+1 respectively.
    """
    d,v = b//a,a*sum(n for n,_ in z)
    h = abs(advance)
    if closed:
        P,N = v*h,(v+1)*h
        length = 2*v+1
    elif advance>0:
        P,N = (v+m-1)*h,v*h
        length = 2*v+m-1
    else:
        P,N = v*h,(v+m+1)*h
        length = 2*v+1+m
    supply = _Supply(z,W,a,P,N) if finish else None
    final = z if finish else _push(z,1,P-N)

    def at(i):
        def move(lo,n,shift,old,left,right,x,y):
            if lo<0 or n<=0 or lo+n>rows or shift*(n*a-b)<0:
                raise ArithmeticError("invalid walk segment")
            return _Frame(z if finish else _push(z,1,(x-y)*h),
                          _runs((lo,left)),(n,old),
                          (*_runs((rows-lo-n,right)),*post),
                          shift,joint=0 if finish else 1,supply=supply,
                          plus=x*h,minus=y*h)

        if closed or advance>0:
            if i<2*v-int(closed):
                j,back = divmod(i,2)
                return move(j+back,d+1-back,-h if back else h,
                            w+h if back else w,w+h,w,j+back,j)
            if closed:
                if i==2*v-1:
                    return move(d,v,-h,w+h,w+h,w,v,v-1)
                return move(0,d,-h,w+h,w,w,v,v)
            j = i-2*v
            left = v+j*(d+1)
            width = rows-left if j==m-2 else d+1
            return move(left,width,h,w,w+h,w,v+j,v)
        if i==0:
            return move(0,d,-h,w,w,w,0,0)
        if i<=2*v:
            j,back = divmod(i-1,2)
            if back:
                return move(d-j-1,d+1,h,w-h,w-h,w,j,j+2)
            return move(d-j,d,-h,w,w-h,w,j,j+1)
        j = i-1-2*v
        left = d-v+j*(rows-d+v)//m
        end = d-v+(j+1)*(rows-d+v)//m
        return move(left,end-left,-h,w,w-h,w,v,v+j+1)
    return (length,at),final


def _one(frame):
    return 1,lambda i: frame


def _initial(c,W,blocks):
    a,b,alpha,beta = c.a,c.b,c.alpha,c.beta
    t = c.strip
    D,F,s = t.D,t.F,t.sign
    C,d = b-D,b//a
    m = t.S-beta
    name,idx = c.kind,c.index
    floor = 0
    if name=="convert":
        floor = a*b
        beta -= a
    z = ((beta,0),)
    remainder = c.error+(c.upper-c.lower)*a-c.minimum

    def add(pre,n,at,post,shift,joint=0,fill=0):
        nonlocal z
        blocks.append(_one(_Frame(z,pre,(n,at),post,shift,joint,fill,floor=floor)))
        z = _push(z,joint,shift)

    def correction(rows,m,phase,shift,post=()):
        nonlocal z
        if shift:
            block,z = _walk(z,W,a,b,rows,m,phase,shift,post,not remainder)
            blocks.append(block)

    if name in ("convert","shorten","group"):
        if not D or m==0:
            add((),alpha,0,(),D)
        elif name!="group" and m==2:
            add((),d,0,((alpha-d,0),),-D,1)
            add(((d,-D),),alpha-d,0,(),-D,1)
        else:
            add((),alpha,0,(),s*D,m)
        if name=="shorten":
            return 0
    elif name=="split":
        q = idx
        unit = (q*b+s*(-s*q*b%a))//a
        count = (m+q-1)//q
        k = m-q*(count-1)
        z0 = z

        def part(i):
            first = unit*i
            size = alpha-first if i==count-1 else unit
            after = alpha-first-size
            return _Frame(_push(z0,q,i*s*D),_runs((first,s*D)),(size,0),
                          _runs((after,0)),s*D,k if i==count-1 else q)

        blocks.append((count,part))
        z = _push(_push(z0,q,(count-1)*s*D),k,s*D)
    elif name=="bridge":
        groups = _bridge(t,beta,c)
        sizes = tuple(n*copies for _,n,_,copies in groups)
        heights = tuple(k*copies for k,_,_,copies in groups)
        if sum(sizes)!=alpha:
            raise ArithmeticError("bridge height")
        P = D-D%a
        phase = [P,P,0]
        add((),sizes[0]+sizes[1],0,((sizes[2],0),),P,fill=heights[0]+heights[1])
        # Independent shifts. Process larger numbers of bands first.
        for j in sorted(range(3),key=lambda j:-groups[j][0]):
            bands,n,shift,copies = groups[j]
            terms = tuple(zip(sizes,phase))

            def group(i,j=j,z0=z,k=bands,n=n,d=shift,base=terms):
                total,at = base[j]
                pre = (*base[:j],*_runs((i*n,at+d)))
                post = (*_runs((total-(i+1)*n,at)),*base[j+1:])
                return _Frame(_push(z0,k,i*d),pre,(n,at),post,d,k)

            blocks.append((copies,group))
            z = _push(z,bands,copies*shift)
            phase[j] += shift
        if phase!=[D,D-a,D-a]:
            raise ArithmeticError("bridge phases")
        add(((sizes[0],D),),sizes[1]+sizes[2],D-a,(),a,fill=heights[1]+heights[2])
    elif name=="mixed":
        pre = ()
        for rank,(bands,n,shift,copies) in enumerate(_mixed(t,beta,c)):
            funding = None
            if rank==1 and not remainder and _unit_tail(t,beta,c):
                net = copies*shift
                funding = _Supply(z,W,a,max(net,0),max(-net,0))

            def move(i,z0=z,k=bands,unit=n,delta=shift,prior=pre,allocation=funding):
                height = sum(size for size,_ in prior)+unit*i
                before = (*prior,*_runs((unit*i,delta)))
                after = _runs((alpha-height-unit,0))
                if allocation is not None:
                    return _Frame(z0,before,(unit,0),after,delta,supply=allocation,
                                  plus=max(0,i*delta),minus=max(0,-i*delta))
                return _Frame(_push(z0,k,i*delta),before,(unit,0),after,delta,k)

            blocks.append((copies,move))
            z = _push(z,bands,copies*shift)
            pre = (*pre,(n*copies,shift))
    elif name in ("wind","single"):
        h,k,post,T = alpha,m,(),D+idx*b
        if name=="single":
            k = m-c.span
            h = (k*b+(-k*b%a))//a
            add(((h,0),),alpha-h,0,(),-D,c.span)
            post,T = ((alpha-h,-D),),idx*b-D
        P = (T+a//2)//a*a
        add((),h,0,post,P,fill=k)
        correction(h,k,P,T-P,post)
    elif name in ("opposite","extra"):
        correction(alpha,m,0,-s*C if name=="opposite" else -D)
    elif name=="pair":
        h,k = c.span,m-c.span
        rows = (h*b-h*b%a)//a
        x,y = (D-idx*b)%a,(D-c.copies*b)%a
        P,Q = idx*b-D+x,c.copies*b-D+y
        width = D-x-y
        if min(width,P,Q)<0:
            raise ArithmeticError("inconsistent two-part cover")
        add((),alpha-rows,0,((rows,0),),P,fill=k)
        sizes = rows,alpha-2*rows,rows
        phase = [P,P,0]
        for bands,i,shift in sorted(((h,0,-x),(m-2*h,1,width),(h,2,-y)),reverse=True):
            terms = tuple(zip(sizes,phase))
            add(terms[:i],sizes[i],phase[i],terms[i+1:],shift,bands)
            phase[i] += shift
        add(((rows,-D),),alpha-rows,-y,(),Q,fill=k)
    else:
        raise ArithmeticError("unrecognized motion")
    conversion = sum(n for n,_ in blocks) if floor else 0
    if remainder:
        block,_ = _walk(z,W,a,b,alpha+(b if floor else 0),0,W,remainder,closed=True)
        blocks.append(block)
    return conversion

def _perfect(c):
    W,H,a,b = c.W,c.H,c.a,c.b
    if not (W%b or H%a):
        return [Grid(0,0,b,a,W//b,H//a)]
    if not (W%a or H%b):
        return [Grid(0,0,a,b,W//a,H//b)]
    if W%(a*b)==0:
        return [g for g in (Grid(0,0,b,a,W//b,c.alpha),
                             Grid(0,c.alpha*a,a,b,W//a,c.beta)) if g.rows]
    k = W*pow(b,-1,a)%a
    return [g for g in (Grid(0,0,b,a,k,H//a),
                         Grid(k*b,0,a,b,(W-k*b)//a,H//b)) if g.columns]


class Schedule:
    """Indexed packing in the original normalized axis order.

    Index frames from 0. In the final, extra frame each part is one
    independent grid, including possible conversion or restoration grids.
    Earlier frames have horizontal parts then vertical parts, then an
    optional filler. A slot can be empty. Use parts(i), runs(i,h) and
    grid_at(i,h,r) for direct access, even with exponential indices.
    """
    def __init__(self,A,B,u,v,*,plan=None):
        if plan is not None and not verify_circle(A,B,u,v,1,plan):
            raise ValueError("invalid circle schedule")
        c = circle(A,B,u,v) if plan is None else plan
        if c is None:
            raise ValueError("no circle schedule for this input")
        self.plan = c
        self.flip = _compact(A,B,u,v)[4]
        self.count = c.lower
        self.blocks,self.extra = [],[]
        W,H,a,b = c.W,c.H,c.a,c.b
        self.width = W
        self.frame = (32*c.beta+40)*a*b
        if c.kind=="perfect":
            self.extra = _perfect(c)
        else:
            if c.kind=="shorten":
                k = W*pow(b,-1,a)%a
                self.width = W-k*b
                if k:
                    self.extra.append(Grid(self.width,0,b,a,k,H//a))
            idx = _initial(c,self.width,self.blocks)
            if idx:
                cut = (W*pow(a,-1,b)%b)*a
                if cut:
                    self.extra.append(Grid(0,0,a,b,cut//a,a))
                end = W if idx==sum(n for n,_ in self.blocks) else idx*self.frame+W%b
                self.extra.append(Grid(cut,0,b,a,(end-cut)//b,b))
        self.moves = sum(n for n,_ in self.blocks)
        if (1+self.moves)*self.frame>self.width:
            raise ArithmeticError("insufficient frame reserve")

    def _get(self,i):
        if type(i) is not int or i<0:
            raise IndexError(i)
        for n,func in self.blocks:
            if i<n:
                return func(i)
            i -= n
        if i==0:
            return None
        raise IndexError(i)

    def parts(self,i):
        z = self._get(i)
        return len(self.extra) if z is None else len(z.rows)+z.B+int(bool(z.fill))

    def runs(self,i,h):
        if type(h) is not int or not 0<=h<self.parts(i):
            raise IndexError(h)
        z = self._get(i)
        return 1 if z is None else z.count(h)

    def grid_at(self,i,h,r):
        if type(r) is not int or not 0<=r<self.runs(i,h):
            raise IndexError((i,h,r))
        z = self._get(i)
        if z is None:
            g = self.extra[h]
        else:
            last = i+1==self.moves
            stop = self.width if last else (i+1)*self.frame
            g = z.grid(self.plan.a,self.plan.b,i*self.frame,stop,last,h,r)
        if g is not None and self.flip:
            g = Grid(g.y,g.x,g.h,g.w,g.rows,g.columns)
        return g


def circle_grids(A,B,u,v,*,max_slots=20000,plan=None):
    """Optional explicit replay, followed by the independent grid verifier."""
    s = Schedule(A,B,u,v,plan=plan)
    out = []
    if max_slots is not None and (type(max_slots) is not int or max_slots<0):
        raise ValueError("nonnegative slot limit or None required")
    for i in range(s.moves+1):
        for j in range(s.parts(i)):
            m = s.runs(i,j)
            if max_slots is not None:
                if m>max_slots:
                    raise SearchLimit("explicit schedule too large")
                max_slots -= m
            for r in range(m):
                g = s.grid_at(i,j,r)
                if g is not None:
                    out.append(g)
    if (sum(g.columns*g.rows for g in out)!=s.count or
            not verify_grids(A,B,u,v,s.count,out)):
        raise ArithmeticError("count or geometry mismatch")
    return tuple(out)
