"""Boundary-shuffle certificates on a rectangular kernel.

Requires cell_solver.py, marked_lines.py, stair_reader.py and waste_kernel.py.
The five fields are the integral board W,H,a,b,N already on the geometric
branch, with 13 <= a < b, W >= H >= ab and positive waste.
"""
from bisect import bisect_left
from collections import defaultdict
from itertools import product
from math import gcd

from cell_solver import Formula,Cell,Impossible,need,pixels
from marked_lines import Bits,advance,restore,turn
from stair_reader import tile


def between(lo,hi,marks):
    x=lo
    for y in sorted(marks):
        yield x,y
        x=y+1
    yield x,hi


def spacing(limit,residues,a,b):
    m=3*b
    M=m*(a//12)
    costs=[0]*m
    for v in residues:costs[v%m]+=1
    r=costs.index(min(costs))
    def lines(T):return [x for x in range(r,limit,T) if m-1<=x<=limit-m]
    return lines(m),lines(M)


def bound(points,pos,lo,hi):
    """Border of one fine interval, or the separator through the vacancy."""
    j=bisect_left(points,pos)
    if j<len(points) and points[j]==pos:return {pos}
    return {q for q in points[max(0,j-1):j+1] if lo<=q<hi}


def dissect(W,H,a,b,holes):
    X,x0=spacing(W,[x for x,y in holes],a,b)
    Y,y0=spacing(H,[y for x,y in holes],a,b)
    # Also sample the entire column through each vacancy. We will use
    # its order only across a short window containing interior holes.
    obs=set(x0)|{x for x,y in holes}
    strips=[]
    for L,R in between(0,W,x0):
        inside=[(x,y) for x,y in holes if L<=x<R]
        rows=set(y0)
        for x,y in inside:rows.update(bound(Y,y,0,H))
        blocks=[]
        for D,U in between(0,H,rows):
            columns=set()
            for x,y in inside:
                if D<=y<U:columns.update(bound(X,x,L,R))
            obs.update(columns)
            for l,r in between(L,R,columns):
                need(2*b<=min(r-l,U-D) and 2*max(r-l,U-D)<a*b,'short-cell spacing')
                blocks.append((l,r,D,U))
        strips.append((L,R,inside,rows,blocks))
    return obs,strips


class Tape:
    """An observed line. Each symbol represents just one physical tile."""
    def __init__(self,owner,axis,t,span,holes,phases,starts):
        self.owner=owner
        self.axis,self.t=axis,t
        self.id=len(owner.tapes)
        self.lo,self.hi=span
        self.holes=tuple(sorted(holes))
        self.phase=phases
        self.starts=starts
        self.length=tuple(map(len,phases))
        self.pinned={}
        self.split={}
        F=owner.F
        for i,j in product(*map(range,self.length)):
            key=(self.id,i,j)
            F.keys.add(key)
            if i:F.ban((key,1),((self.id,i-1,j),0))
            if j:F.ban(((self.id,i,j-1),1),(key,0))
        for cut in self.holes:self.pin_boundary(cut)
        owner.tapes.append(self)

    def fix(self,prefix):
        i,j=prefix
        U,V=self.length
        need(0<=i<=U and 0<=j<=V,'bad prefix')
        if i and j<V:self.owner.F.ban(((self.id,i-1,j),0))
        if j and i<U:self.owner.F.ban(((self.id,i,j-1),1))

    def prefix(self,pos):
        w=self.owner
        return tuple(w.bits.number(bisect_left(t,pos) if w.bits.write else 0)
                     for t in self.starts)

    def level(self,prefix,pos):
        return self.lo+sum(k*h for k,h in zip(prefix,self.owner.dims))+bisect_left(self.holes,pos)

    def pin_boundary(self,pos):
        need(self.lo<=pos<=self.hi)
        if pos not in self.split:
            q=self.prefix(pos)
            self.fix(q)
            need(self.level(q,pos)==pos,'prefix length')
            self.split[pos]=q
        return self.split[pos]

    def rect(self,pos,type_,i):
        w=self.owner.dims[1-type_]
        start=self.t-(self.t-self.phase[type_][i])%w
        return turn((start,pos,w,self.owner.dims[type_]),self.axis)

    def pin(self,pos):
        if pos in self.pinned:return self.pinned[pos]
        if pos in self.holes:return None
        need(self.lo<=pos<self.hi)
        u=self.owner
        if u.bits.write:
            rect=u.src[(pos,self.t) if self.axis else (self.t,pos)]
            v=turn(rect,self.axis)
            q=self.prefix(v[1])
            kind=u.bits.bit(int(v[3]==u.b))
        else:
            q=self.prefix(pos)
            kind=u.bits.bit()
        self.fix(q)
        self.fix((q[0]+(kind==0),q[1]+(kind==1)))
        start=self.level(q,pos)
        need(start<=pos<start+u.dims[kind],'terminal does not cover junction')
        self.pinned[pos]=self.rect(start,kind,q[kind])
        return self.pinned[pos]

    def trace(self,z):
        i=j=0
        m,n=self.length
        line={}
        pos=self.lo
        while pos<self.hi:
            if pos in self.holes:
                pos+=1
                continue
            need(i<m or j<n,'early line end')
            kind=int(i==m or (j<n and not z[self.id,i,j]))
            rect=self.rect(pos,kind,j if kind else i)
            i+=1-kind
            j+=kind
            for _ in range(self.owner.dims[kind]):
                need(pos<self.hi and pos not in self.holes,'bad tile contact')
                line[pos]=rect
                pos+=1
        need((i,j)==self.length,'unused contacts')
        return line

    def portion(self,lo,hi,from_left,freeze):
        p=self.pin_boundary(lo)
        q=self.pin_boundary(hi)
        need(p[0]<=q[0] and p[1]<=q[1])
        if freeze=='ranks':
            # A short window has <6b positions. Record where each of its
            # long contacts falls among the short ones.
            for j in range(p[1],q[1]):
                start=self.starts[1][j] if self.owner.bits.write else 0
                value=bisect_left(self.starts[0],start) if self.owner.bits.write else 0
                i=self.owner.bits.number(value)
                need(p[0]<=i<=q[0],'bad long-contact rank')
                self.fix((i,j))
                self.fix((i,j+1))
        elif freeze=='bits':
            i,j=p
            while (i,j)!=q:
                guess=0
                if self.owner.bits.write:
                    guess=int(i==q[0] or (j<q[1] and self.starts[1][j]<self.starts[0][i]))
                k=self.owner.bits.bit(guess)
                i+=1-k
                j+=k
                need(i<=q[0] and j<=q[1],'bad explicit order')
                self.fix((i,j))
        out=[]
        for k in (0,1):
            w=self.owner.dims[1-k]
            out.append(tuple((w-1-(self.t-self.phase[k][i])%w if from_left
                              else (self.t-self.phase[k][i])%w)
                             for i in range(p[k],q[k])))
        return (self.id,p),tuple(out)


class Read:
    def __init__(self,X,data=None,T=None):
        self.cap=bound_bits(*X)
        self.W,self.H,self.a,self.b,self.n=X
        self.dims=self.a,self.b
        self.bits=Bits(self.W.bit_length()+1,data)
        self.src={}
        self.F=Formula()
        self.tapes=[]
        self.vertical=[]
        self.solver=[]
        self.ordinary=[]
        self.stats=defaultdict(int)
        self.k=self.W*self.H-self.a*self.b*self.n
        if data is None:
            need(len(T)==self.n)
            for rect in T:
                x,y,w,h=rect
                need({w,h}==set(self.dims) and 0<=x<=self.W-w and 0<=y<=self.H-h)
                for q in pixels(rect):
                    need(q not in self.src)
                    self.src[q]=rect
        else:
            p=self.a*self.b
            minimum=2*(self.k+(self.W//p)*(self.H//p))*self.bits.d
            need(type(data)==bytes and minimum<=len(data)*8
                 and len(data)<=(self.cap+7)//8,'word length')
        self.holes=self.getholes()

    def getholes(self):
        itr=iter((x,y) for x,y in product(range(self.W),range(self.H)) if (x,y) not in self.src)
        seen=set()
        last=(-1,-1)
        for _ in range(self.k):
            x,y=next(itr) if self.bits.write else (0,0)
            x,y=self.bits.number(x),self.bits.number(y)
            need((x,y)>last and x<self.W and y<self.H,'hole list')
            seen.add((x,y))
            last=(x,y)
        return seen

    def truth(self,axis,t,interval):
        starts=[[],[]]
        phases=[[],[]]
        if self.bits.write:
            left,right=interval
            while left<right:
                r=self.src.get((left,t) if axis else (t,left))
                if r is None:
                    left+=1
                    continue
                x,y,w,h=turn(r,axis)
                need(y==left and y+h<=right,'source slice')
                k=int(h==self.b)
                starts[k].append(y)
                phases[k].append(x%w)
                left+=h
        return starts,phases

    def sweep(self,axis,marks,ranges,vacancies):
        if not marks:return {}
        profiles={}
        last=max(marks)
        old=(0,0)
        short=[[],[]]
        previous=[[],[]]
        starts=[[],[]]
        before=()
        q=0 if axis else self.H//(self.a*self.b)
        for t in range(last+1):
            interval=ranges(t)
            l,r=interval
            after=sorted(vacancies.get(t,()))
            need(0<=l<=r and all(l<=v<r for v in after),'scan window')
            for k,h in enumerate(self.dims):
                w=self.dims[1-k]
                base=previous[k] if before or after else short[k]
                short[k]=advance(self.bits,t%w,w,h,base,old,interval,before,after,starts[k])
            if t in marks or (t<last and (after or vacancies.get(t+1))):
                starts,ph=self.truth(axis,t,interval)
                previous=[restore(self.bits,short[k],self.dims[1-k],(r-l)//h,q,ph[k])
                          for k,h in enumerate(self.dims)]
                need(sum(h*len(v) for h,v in zip(self.dims,previous))+len(after)==r-l,'scan length')
                self.stats['reconstructed lines']+=1
                if t in marks:
                    profiles[t]=Tape(self,axis,t,interval,after,previous,starts)
            old,before=interval,after
        return profiles

    def horizontal(self,V,L,R,inside,rows):
        if not rows:return {}
        local=defaultdict(list)
        required=set(rows)
        for x,y in inside:
            local[y].append(x)
            required.update(t for t in (y-1,y,y+1) if 0<=t<self.H)
        for x in (L-1,R):
            if x in V:
                for y in sorted(required):V[x].pin(y)
        # The order here is provisional. Its only use is transporting the
        # two endpoint products across stretches between the pinned queries.
        z=self.F.solve()
        left=V[L-1].trace(z) if L>0 else {}
        right=V[R].trace(z) if R<self.W else {}
        def ranges(y):
            l=left[y][0]+left[y][2] if y in left else L
            r=right[y][0] if y in right else R
            need(L<=l<=r<=R)
            return l,r
        return self.sweep(1,rows,ranges,local)

    def stitch(self,V,H,L,R,block):
        l,r,d,u=block
        corners=[]
        for y in (d-1,u):
            for x in (l-1,r):
                if not (0<=x<self.W and 0<=y<self.H) or (x,y) in self.holes:
                    corners.append((0,0))
                else:
                    v=V[x].pin(y)
                    if L<=x<R:need(H[y].pin(x)==v,'two junctions disagree')
                    i,j,w,h=v
                    corners.append((i+w-l if x<l else r-i,j+h-d if y<d else u-j))
        lo,hi=corners[0],corners[3]
        border=[(V.get(l-1),d+lo[1],u-corners[2][1]),
                (V.get(r),d+corners[1][1],u-hi[1]),
                (H.get(d-1),l+lo[0],r-corners[1][0]),
                (H.get(u),l+corners[2][0],r-hi[0])]
        inside={x for x,y in self.holes if l<=x<r and d<=y<u}
        dirty=bool(inside)
        bad=any(any(low<=v<high for v in tape.holes)
                for tape,low,high in border if tape is not None)
        interfaces=[]
        sides=[]
        for s,(tape,start,end) in enumerate(border):
            if tape is None:
                interfaces.append(None)
                sides.append(None)
                continue
            mode='ranks' if dirty else 'bits' if bad else None
            view,data=tape.portion(start,end,s%2==0,mode)
            interfaces.append(view)
            sides.append(data)
        if dirty:
            self.stats['tiny cells']+=1
            need(max(r-l,u-d)<6*self.b,'expected fine window')
            for x in sorted(inside):
                # Pin the two endpoint contacts, whenever occupied. This
                # fixes both partial pieces even for an overlapping tile
                # that has already been pinned on another line.
                tape=V[x]
                first,last=tape.pin(d),tape.pin(u-1)
                start=first[1]+first[3] if first is not None else d
                end=last[1] if last is not None else u
                need(d<=start<=end<=u,'short column limits')
                tape.portion(start,end,False,'ranks')
                self.vertical.append((tape.id,d,u))
                self.stats['short columns']+=1
            self.ordinary.append(block)
        elif bad:
            self.stats['exceptional cells']+=1
            self.ordinary.append(block)
        else:
            self.stats['logical cells']+=1
            model=Cell(self.a,self.b,r-l,u-d,sides,corners)
            translate={}
            for key in model.F.keys:
                side,i,j=key
                ident,(p,q)=interfaces[side]
                translate[key]=(ident,p+i,q+j)
            for clause in model.F.bans:
                forbidden=[]
                for key,v in clause:forbidden.append((translate[key],v))
                self.F.ban(*forbidden)
            self.solver.append((l,d,model,translate))

    def record(self):
        obs,strips=dissect(self.W,self.H,self.a,self.b,self.holes)
        vacancies=defaultdict(list)
        for x,y in self.holes:vacancies[x].append(y)
        V=self.sweep(0,obs,lambda t:(0,self.H),vacancies)
        modules=[]
        for L,R,inside,marks,blocks in strips:
            H=self.horizontal(V,L,R,inside,marks)
            modules.append((L,R,blocks,H))
        for L,R,blocks,H in modules:
            for block in blocks:self.stitch(V,H,L,R,block)
        self.bits.finish(self.cap)
        self.stats['tapes']=len(self.tapes)
        self.stats['binary variables']=len(self.F.keys)
        self.stats['clauses']=len(self.F.bans)
        self.stats['data bits']=self.bits.i
        return V,modules

    def layout(self,V,modules):
        z=self.F.solve()
        traces={t.id:t.trace(z) for t in self.tapes}
        filled=set(self.holes)
        solution=set()
        def install(rect):
            if rect in solution:return
            x,y,w,h=rect
            need({w,h}==set(self.dims) and 0<=x<=self.W-w and 0<=y<=self.H-h,'containment')
            for c in pixels(rect):
                need(c not in filled,'collision')
                filled.add(c)
            solution.add(rect)
        for L,R,blocks,H in modules:
            for l,r,d,u in blocks:
                for x in (l-1,r):
                    if x not in V:continue
                    line=traces[V[x].id]
                    for y in range(max(d-1,0),min(u+1,self.H)):
                        if y in line:install(line[y])
            for tape in H.values():
                for rect in traces[tape.id].values():install(rect)
        for ident,d,u in self.vertical:
            line=traces[ident]
            for y in range(d,u):
                if y in line:install(line[y])
        for l,d,model,translate in self.solver:
            pins={k:z[key] for k,key in translate.items()}
            for x,y,w,h in model.placement(pins):install((x+l,y+d,w,h))
        for l,r,d,u in self.ordinary:
            rest=set(product(range(l,r),range(d,u)))-filled
            result=tile(rest,self.a,self.b)
            need(result is not None,'exceptional cell completion')
            for rect in result:install(rect)
        need(len(solution)==self.n and len(filled)==self.W*self.H,'incomplete board')
        return sorted(solution)


def bound_bits(W,H,a,b,n):
    need(all(type(x)==int and x>0 for x in (W,H,a,b,n)) and 13<=a<b
         and gcd(a,b)==1 and W>=H>=a*b,'unsupported dimensions')
    p=a*b
    k=W*H-p*n
    need(k>0 and b<=6*k,'unsupported kernel')
    q=H//p
    count=k*(q+1)+(W//p+1)*(q+1)
    return 32768*count*(W.bit_length()+1)


def encode(W,H,a,b,n,tiles,stats=None):
    """Given whole physical tiles (x,y,width,height), encode one witness."""
    rec=Read((W,H,a,b,n),None,tiles)
    rec.record()
    if stats is not None:stats.update(rec.stats)
    return bytes(rec.bits.raw)


def decode(W,H,a,b,n,raw,stats=None):
    """Return a physical packing of the kernel, or None on rejection."""
    try:
        if type(raw) is not bytes:return None
        rec=Read((W,H,a,b,n),raw)
        V,modules=rec.record()
        out=rec.layout(V,modules)
        if stats is not None:stats.update(rec.stats)
        return out
    except (ValueError,OverflowError,AssertionError):
        return None
