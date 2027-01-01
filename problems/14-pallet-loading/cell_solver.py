"""Four shuffled sides on a short cell, in explicit area.

Side order is left, right, bottom, top. Each entry is either None for a
wall or a pair of lists of penetrations, first for contact length a then b.
Corners are (width,height) in SW, SE, NW, NE order. A comparison key
(side,i,j) means that short contact i is before long contact j.
"""
from collections import Counter,defaultdict
from dataclasses import dataclass
from itertools import product,combinations
from math import gcd


class Impossible(ValueError):
    pass


def need(test,why='infeasible'):
    if not test:
        raise Impossible(why)


def assignments(keys):
    keys=sorted(set(keys))
    for z in product((0,1),repeat=len(keys)):
        yield dict(zip(keys,z))


def inv_cycle(values,w):
    """w times inverse of cyclic convolution by the all-ones length w."""
    h=len(values)
    out=[0]*h
    for i in range(1,h):
        k=i*w%h
        out[k]=out[(k-w)%h]+w*(values[k]-values[k-1])
    scale=sum(values)-sum(out)
    need(scale%h==0)
    return [x+scale//h for x in out]


def transpose(A):
    return list(map(list,zip(*A)))


def invert(cells,w,h):
    T=[[0]*w for i in range(h)]
    for (x,y),weight in cells.items():
        T[x%h][y%w]+=weight
    C=transpose([inv_cycle(row,h) for row in T])
    D=transpose([inv_cycle(col,w) for col in C])
    lo=min(map(min,D))
    need(all(v-lo in (0,h*w) for row in D for v in row),'slot multiplicity')
    return {(i,j) for i in range(h) for j in range(w) if D[i][j]>lo}


def pixels(rect):
    x,y,w,h=rect
    return product(range(x,x+w),range(y,y+h))


def pairs(z):
    for k,v in z.items():
        yield ((k,v),)
    yield from combinations(z.items(),2)


class Formula:
    """Unary and binary forbidden partial assignments. No SAT package needed."""
    def __init__(self):
        self.keys=set()
        self.bans=set()

    def bad(self,z):
        return any(frozenset(p) in self.bans for p in pairs(z))

    def ban(self,*args):
        self.bans.add(frozenset(args))

    def impose(self,keys,pred,why):
        self.keys.update(keys)
        if not keys:
            need(pred({}),why)
            return
        allz=[z for z in assignments(keys) if not self.bad(z)]
        ok=[z for z in allz if pred(z)]
        need(ok,why)
        if len(ok)==len(allz):return
        accepted={frozenset(p) for z in ok for p in pairs(z)}
        for z in allz:
            if z not in ok:
                blocked=[frozenset(p) for p in pairs(z) if frozenset(p) not in accepted]
                if not blocked:
                    raise AssertionError(('non-binary local test',why,ok,z))
                self.bans.update(blocked)

    def solve(self,given=None):
        # Kosaraju's algorithm, implemented without recursion.
        g=defaultdict(list)
        adj=defaultdict(list)
        def edge(p,q):
            g[p].append(q)
            adj[q].append(p)
        def opposite(l):
            p,v=l
            return p,1-v
        for term in self.bans:
            u,v=min(term),max(term)
            edge(u,opposite(v))
            edge(v,opposite(u))
        for k,v in (given or {}).items():
            need(k in self.keys and v in (0,1),'unrecognized pin')
            edge((k,1-v),(k,v))
        seen=set()
        order=[]
        for k in self.keys:
            for bit in (0,1):
                stk=[((k,bit),False)]
                while stk:
                    p,done=stk.pop()
                    if done:
                        order.append(p)
                    elif p not in seen:
                        seen.add(p)
                        stk.append((p,True))
                        stk.extend((q,False) for q in g[p])
        comp={}
        for i,p in enumerate(reversed(order)):
            todo=[p]
            while todo:
                u=todo.pop()
                if u not in comp:
                    comp[u]=i
                    todo.extend(adj[u])
        need(all(comp[k,0]!=comp[k,1] for k in self.keys),'inconsistent implications')
        answer={k:int(comp[k,1]>comp[k,0]) for k in self.keys}
        need(not any(all(answer[k]==v for k,v in term) for term in self.bans))
        need(not given or all(answer[k]==v for k,v in given.items()))
        return answer


@dataclass
class Virtual:
    keys:set
    # maps (choice bits) to physical end exclusions and activation set
    lookup:dict
    low:tuple
    high:tuple
    blank:bool=False

    def get(self,z):
        return self.lookup[tuple(z[k] for k in sorted(self.keys))]


class Cell:
    def __init__(self,a,b,W,H,sides,corners=((0,0),)*4):
        need(all(type(n)==int for n in (a,b,W,H)) and 2<=a<b and gcd(a,b)==1
             and 0<min(W,H) and max(W,H)<a*b,'dimensions')
        need(len(sides)==len(corners)==4,'number of sides')
        need(all(type(w)==type(h)==int and 0<=w<min(b,W+1) and 0<=h<min(b,H+1)
                 for w,h in corners),'corner range')
        self.a,self.b,self.P=a,b,a*b
        self.W,self.H=W,H
        self.corners=corners
        self.dims=(a,b)
        self.sides=sides
        self.F=Formula()
        self.end=[(corners[0][1],corners[2][1]),(corners[1][1],corners[3][1]),
                  (corners[0][0],corners[1][0]),(corners[2][0],corners[3][0])]
        self.side_length=(H,H,W,W)
        self.origin={}
        self.pre={}
        self.slot=[set(),set()]
        self.rset=set()
        if b<=max(W,H):
            self.rset={i*a+j*b for i in range(b) for j in range(a)
                       if i*a+j*b<=max(W,H)}
        self.lines=[[],[]]
        self.prep()

    def R(self,x):
        return int(x in self.rset)

    def sideprep(self,s):
        a,b=self.a,self.b
        S=self.sides[s]
        low,high=self.end[s]
        size=self.side_length[s]
        if S is None:
            need((low,high)==(0,0),'wall ends')
            need(self.corners[s%2 if s<2 else 2*(s%2)]==(0,0),'wall corner')
            need(self.corners[(s%2+2) if s<2 else 2*(s%2)+1]==(0,0),'wall corner')
            return
        need(len(S)==2 and low+high+len(S[0])*a+len(S[1])*b==size,'contact length')
        for t in (0,1):
            for i,u in enumerate(S[t]):
                need(type(u)==int and 0<=u<self.dims[1-t] and u<=(self.W,self.H)[s//2],
                     'penetration')
                self.origin[s,t,i]=low+i*self.dims[t]
        # An earlier short token stays earlier in its own sequence.
        for i,j in product(range(len(S[0])),range(len(S[1]))):
            k=(s,i,j)
            self.F.keys.add(k)
            if i:
                self.F.ban((k,1),((s,i-1,j),0))
            if j:
                self.F.ban(((s,i,j-1),1),(k,0))
        # At a fixed residue, y selects the earlier of its two eligible tokens.
        for y in range(size):
            choices=[]
            for t in (0,1):
                h,w=self.dims[t],self.dims[1-t]
                diff=y-low
                i=diff*pow(h,-1,w)%w
                if i<len(S[t]) and i*h<=diff:
                    choices.append((s,t,i))
            self.pre[s,y]=tuple(choices)

    def compare(self,k,other_count):
        s,t,i=k
        # Predicate: the number of opposite predecessors is >= other_count.
        if other_count<=0:return None,1
        if other_count>len(self.sides[s][1-t]):return None,0
        return ((s,other_count-1,i),1) if t else ((s,i,other_count-1),0)

    def near(self,k,end,depth):
        s,t,i=k
        start=self.origin[k]
        h,w=self.dims[t],self.dims[1-t]
        if end:
            return self.compare(k,(self.side_length[s]-depth-start-h)//w+1)
        key,val=self.compare(k,(depth-start+w-1)//w)
        return key,1-val

    def interference(self):
        for v,u in product((0,1),(2,3)):
            V,U=self.sides[v],self.sides[u]
            if V is None or U is None:continue
            for t,l in product(range(2),repeat=2):
                for i,p in enumerate(V[t]):
                    if not p:continue
                    for j,q in enumerate(U[l]):
                        if not q:continue
                        A=self.near((v,t,i),u==3,q)
                        B=self.near((u,l,j),v==1,p)
                        if (None,0) in (A,B):continue
                        bad=[k for k in (A,B) if k[0] is not None]
                        need(bad,'unavoidable corner intersection')
                        self.F.ban(*bad)

    def contact_order(self,s,z):
        S=self.sides[s]
        if S is None:return []
        i=j=0
        out=[]
        while i<len(S[0]) or j<len(S[1]):
            if i<len(S[0]) and (j==len(S[1]) or z[s,i,j]):
                out.append((s,0,i))
                i+=1
            else:
                out.append((s,1,j))
                j+=1
        return out

    def collars(self,z):
        for j,(w,h) in enumerate(self.corners):
            if w*h:yield (self.W-w if j%2 else 0,self.H-h if j//2 else 0,w,h)
        for s in range(4):
            v=self.end[s][0]
            for token in self.contact_order(s,z):
                _,t,i=token
                h=self.dims[t]
                p=self.sides[s][t][i]
                if p:
                    if s<2:yield (0 if s==0 else self.W-p,v,p,h)
                    else:yield (v,0 if s==2 else self.H-p,h,p)
                v+=h

    def selection(self,s,t):
        C=self.pre.get((s,t),())
        if len(C)<2:return set(),C
        return {(s,C[0][2],C[1][2])},C

    def endpoint(self,s,t,z):
        keys,options=self.selection(s,t)
        if self.sides[s] is None:return 0
        if options:
            q=options[0] if not keys or z[next(iter(keys))] else options[1]
            return self.sides[s][q[1]][q[2]]
        end=int(self.R(t-self.end[s][0]))
        j=s%2+2*end if s<2 else end+2*(s%2)
        return self.corners[j][s//2]

    def dummy(self,axis,t):
        idx=2-2*axis
        height=(self.H,self.W)[axis]
        codes=Counter()
        for end in (0,1):
            s=idx+end
            if self.sides[s] is None:continue
            for j in (0,1):
                for i,u in enumerate(self.sides[s][j]):
                    skip=self.R(t-height+u) if end else 1-self.R(t-u)
                    if skip:
                        residue=self.origin[s,j,i]%self.dims[1-j]
                        codes[residue,j^1^axis]+=1
        need(max(codes.values(),default=0)<=1,'duplicate dummy')
        return set(codes)

    def intervals(self,axis,L,R):
        span=(self.W,self.H)[axis]
        n=span-L-R
        need(n>=0,'bad interval')
        A=n*pow(self.b,-1,self.a)%self.a
        B=(n-A*self.b)//self.a
        need(B>=0,'unfillable row')
        return {((L+j*self.b)%self.a,axis) for j in range(A)} | {
            ((L+j*self.a)%self.b,axis^1) for j in range(B)}

    def virtual(self,axis,t):
        lo=2*axis
        opts1,left=self.selection(lo,t)
        opts2,right=self.selection(lo+1,t)
        keys=opts1|opts2
        blank=self.sides[2-lo] is None and not self.R(t)
        if blank:
            need(not keys,'nonempty blank')
            return Virtual(set(),{():(0,0,set())},left,right,True)
        dummy=self.dummy(axis,t)
        lookup={}
        for z in assignments(keys):
            l=self.endpoint(lo,t,z)
            r=self.endpoint(lo+1,t,z)
            try:
                slots=self.intervals(axis,l,r)
            except Impossible:
                continue
            if dummy<=slots:
                lookup[tuple(z[k] for k in sorted(keys))]=(l,r,slots-dummy)
        self.F.impose(keys,lambda z:tuple(z[k] for k in sorted(keys)) in lookup,
                      ('unavailable row',axis,t))
        return Virtual(keys,lookup,left,right)

    def slotbits(self,axis):
        height=(self.H,self.W)[axis]
        span=(self.W,self.H)[axis]
        lines=self.lines[axis]
        lines.extend(self.virtual(axis,t) for t in range(height))
        for t,line in enumerate(lines):
            for ori in (0,1):
                h,w=self.dims[ori^axis],self.dims[1^ori^axis]
                for u in range(h):
                    k=(u,ori)
                    slot=(u,t%w) if not axis else (t%w,u)
                    if slot not in self.slot[ori]:
                        self.F.impose(line.keys,lambda z:k not in line.get(z)[2],'empty slot')
                        continue
                    # A present slot must fit at both the current and the
                    # terminal probe in this progression, with one start.
                    need(u+w<=span and t%w+h<=height,'unreachable slot')
                    terminal=lines[height-1-(height-1-t)%w]
                    need(not terminal.keys,'variable terminal probe')
                    L,R,final=terminal.get({})
                    need(k in final,'missing terminal slot')
                    inv=pow(w,-1,h)
                    i0=((u-L)*inv)%h
                    j0=((span-R-w-u)*inv)%h
                    def stronger(z):
                        l,r,active=line.get(z)
                        if k not in active:return True
                        i=((u-l)*inv)%h
                        j=((span-r-w-u)*inv)%h
                        return max(i0,i)+max(j0,j)+1<h
                    self.F.impose(line.keys,stronger,'terminal ranks')
                    if t+w>height-h:
                        self.F.impose(line.keys,lambda z:k in line.get(z)[2],'late start')
                    if t<w:continue
                    old=self.lines[axis][t-w]
                    self.F.impose(line.keys|old.keys,
                                  lambda z:k not in old.get(z)[2] or k in line.get(z)[2],
                                  ('monotone',slot,t,axis))

    def pin(self,line,axis,s,off,x,y):
        # A failed probe of any one contact forces the starting-coordinate
        # threshold in the perpendicular virtual line, independent of order.
        for _,j,i in self.selection(s,y)[1]:
            h=self.dims[j]
            if self.R(x-self.sides[s][j][i]):continue
            ori=j^axis
            tag=(y%self.dims[1-j],ori)
            if off:
                span=(self.W,self.H)[axis]
                xx=span-self.a-self.b-x
                slot=(xx%h,tag[0]) if not axis else (tag[0],xx%h)
                if slot not in self.slot[ori]:continue
            self.F.impose(line.keys,lambda z: (tag in line.get(z)[2])==bool(off),
                          ('reflected dummy',s,off,x,y))

    def pins(self):
        m=self.a+self.b
        for x in range(self.W-m+1):
            for y in range(self.H-m+1):
                for j in (0,1):
                    self.pin(self.lines[1][x],0,j,j,self.W-m-x if j else x,y)
                    self.pin(self.lines[0][y],1,j+2,j,self.H-m-y if j else y,x)

    def probe(self,x,y):
        row,col=self.lines[0][y],self.lines[1][x]
        def interval(start,length,x):
            return self.R(x-start)-self.R(x-start-length)
        constant=self.R(x)*self.R(y)
        for j,(w,h) in enumerate(self.corners):
            l=self.W-w if j%2 else 0
            d=self.H-h if j//2 else 0
            constant-=interval(l,w,x)*interval(d,h,y)

        def equal(z):
            rhs=constant
            left,right,Y=row.get(z)
            low,high,X=col.get(z)
            if row.low:rhs-=interval(0,left,x)
            if row.high:rhs-=interval(self.W-right,right,x)
            if col.low:rhs-=interval(0,low,y)
            if col.high:rhs-=interval(self.H-high,high,y)
            lhs=sum((x%self.dims[q],q) in Y and (y%self.dims[1-q],q) in X for q in (0,1))
            return lhs==rhs

        self.F.impose(row.keys|col.keys,equal,('probe',x,y))

    def prep(self):
        for s in range(4):self.sideprep(s)
        if self.b>max(self.W,self.H):
            # No long contact or interior tile can occur. Avoid the
            # potentially enormous slot table when b is given in binary.
            self.placement({})
            return
        self.interference()
        pattern=Counter(product(range(self.W),range(self.H)))
        for c in self.collars(defaultdict(int)):
            pattern.subtract(pixels(c))
        self.slot[0]=invert(pattern,self.b,self.a)
        self.slot[1]=invert(pattern,self.a,self.b)
        need(sum(map(len,self.slot))*self.P==sum(pattern.values()),'interior count')
        for ori,slots in enumerate(self.slot):
            w,h=self.dims[1-ori],self.dims[ori]
            need(all(x+w<=self.W and y+h<=self.H for x,y in slots),'impossible slots')
        for axis in (0,1):
            self.slotbits(axis)
        self.pins()
        for x,y in product(range(self.W),range(self.H)):
            self.probe(x,y)

    def placement(self,z):
        starts={}
        for axis in (0,1):
            for t,line in enumerate(self.lines[axis]):
                for r,ori in line.get(z)[2]:
                    m=self.dims[1^ori^axis]
                    slot=(r,t%m) if axis==0 else (t%m,r)
                    need(slot in self.slot[ori],'unassigned slot')
                    starts.setdefault((slot,ori,axis),t)
        out=[]
        for ori in (0,1):
            for slot in self.slot[ori]:
                x=starts[slot,ori,1]
                y=starts[slot,ori,0]
                out.append((x,y,self.dims[1-ori],self.dims[ori]))
        free=set(product(range(self.W),range(self.H)))
        for box in list(self.collars(z))+out:
            for pixel in pixels(box):
                need(pixel in free,'physical overlap')
                free.remove(pixel)
        need(not free,'uncovered cell')
        return out
