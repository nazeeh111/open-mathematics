"""Full tile-phase interfaces on marked rows and columns.

The supplied words record each orientation separately. Only the number
of opposite letters preceding selected markers remains to be guessed.
"""
from typing import NamedTuple
from itertools import combinations_with_replacement
from math import gcd
import labeled as lab
import winding
from stair_reader import H,V,append,points,boundary,domain,labeling,components,tile


class Line(NamedTuple):
    axis:int
    t:int
    low:int
    high:int
    A:tuple
    B:tuple


def pins(seq,w):
    r=0
    for i,x in enumerate(seq):
        r=1 if i==0 or x!=seq[i-1] else r+1
        if r%w==0:yield i


def raw(tiles,a,b,axis,t,low,high):
    seq=[]
    for x,y,u,v in tiles:
        if axis:x,y,u,v=y,x,v,u
        if x<=t<x+u and y<high and y+v>low:
            lab.need(low<=y<y+v<=high)
            seq.append((y,int(v==b),x%u))
    seq.sort()
    return (Line(axis,t,low,high,*(tuple(j for y,d,j in seq if d==k) for k in (0,1))),
            ''.join('AB'[d] for y,d,j in seq))


def certificate(line,a,b,shuffle):
    lab.need(type(shuffle)==str and set(shuffle)<=set('AB'))
    out=[]
    for seq,letter,w in [(line.A,'A',b),(line.B,'B',a)]:
        positions=[j for j,x in enumerate(shuffle) if x==letter]
        lab.need(len(positions)==len(seq))
        out.append(tuple(positions[i]-i for i in pins(seq,w)))
    return tuple(out)


def options(lines,a,b):
    """Iterate the candidate ranks. Search can be exponential."""
    fields=[]
    for L in lines:
        fields.extend([(len(L.B),len(tuple(pins(L.A,b)))),(len(L.A),len(tuple(pins(L.B,a))))])
    # O(total record count) auxiliary memory, independent of the number of guesses.
    ds=[]
    it=[]
    while True:
        if len(ds)==len(fields):
            yield tuple((ds[2*i],ds[2*i+1]) for i in range(len(lines)))
            if not ds:return
            ds.pop()
        if len(it)==len(ds):
            n,k=fields[len(ds)]
            it.append(combinations_with_replacement(range(n+1),k))
        x=next(it[-1],None)
        if x is None:
            it.pop()
            if not ds:return
            ds.pop()
        else:ds.append(x)


def detour(g,d,axis,delta,h):
    return append(append(append(g,axis,-delta,d),1-axis,h,d),axis,delta,d)


def check_lines(F,a,b,lines):
    lab.need(type(a)==type(b)==int and 2<=a<b and gcd(a,b)==1)
    lab.need(all(type(x)==type(y)==int for x,y in F))
    for L in lines:
        lab.need(isinstance(L,Line) and all(type(x)==int for x in L[:4]))
        lab.need(L.axis in (0,1) and 0<L.high-L.low<=len(F))
        for seq,w in [(L.A,b),(L.B,a)]:
            lab.need(type(seq)==tuple and all(type(r)==int and 0<=r<w for r in seq))
        lab.need(a*len(L.A)+b*len(L.B)==L.high-L.low)
        def point(y):return (y,L.t) if L.axis else (L.t,y)
        lab.need(all(point(y) in F for y in range(L.low,L.high)))
        lab.need(point(L.low-1) not in F and point(L.high) not in F)


def locate(L,a,b,fa,fb,ta,tb,ranks):
    """Derive the complete geometry and corner labels of specified tiles."""
    lab.need(len(ranks)==2)
    def point(y):return (y,L.t) if L.axis else (L.t,y)
    bottom=point(L.low)
    pref=[]
    for seq,d,h,f,tw in [(L.A,b,a,fb,tb),(L.B,a,b,fa,ta)]:
        g=[f[bottom]]
        for x in seq:g.append(detour(g[-1],d,L.axis,(L.t-x)%d,h))
        top=point(L.high)
        if lab.plus(tw.power(tw.segment(bottom,top)),g[-1],d)!=f[top]:return None
        pref.append(g)
    out=[]
    for k,(seq,other,d,w,h) in enumerate(((L.A,L.B,b,b,a),(L.B,L.A,a,a,b))):
        marks=list(pins(seq,w))
        values=ranks[k]
        lab.need(type(values)==tuple and len(marks)==len(values))
        lab.need(all(type(x)==int and 0<=x<=len(other) for x in values))
        lab.need(tuple(sorted(values))==values)
        for i,j in zip(marks,values):
            u,v=(j,i) if k else (i,j)
            y=L.low+a*u+b*v
            l=L.t-(L.t-seq[i])%d
            rect=(y,l,h,w) if L.axis else (l,y,w,h)
            p=point(y)
            gs=[]
            for s,d1,t in ((pref[1][v],a,ta),(pref[0][u],b,tb)):
                gs.append(lab.plus(t.power(t.segment(bottom,p)),s,d1))
            out.append((rect,p,*gs))
    return out


def solve(cells,a,b,lines,guesses=None,labels=None,twist=None,commutators=None,
          frame=winding.Frame()):
    """Solve for the raw words. Without guesses the rank search is exhaustive.

    labels=None requires a region with connected complement and one connected
    boundary graph. For prescribed data the same two modes as the labeled solvers
    are available, including an explicit pair of transports and optional odd commutator frame when a=2.
    """
    F=set(cells)
    lines=tuple(lines)
    check_lines(F,a,b,lines)
    if len(F)%(a*b):return None
    if not F:return []
    bd=boundary(F)
    if labels is None:
        lab.need(twist is None and commutators is None and domain(F))
        labels=tuple(labeling(bd,d,min(bd)) for d in (a,b))
        if None in labels:return None
    fa,fb=map(dict,labels)
    lab.need(set(fa)==set(fb)==set(bd))
    if commutators is not None:
        lab.need(twist is None and a==2)
        ta=lab.Twist(2,winding.generator(2),commutators[0])
        frame.check(b)
        tb=lab.Twist(b,winding.generator(b,frame),commutators[1])
    else:
        ta=lab.Twist(a) if twist is None else twist
        tb=lab.Twist(b)
    for f,d,tw in ((fa,a,ta),(fb,b,tb)):
        lab.need(isinstance(tw,lab.Twist) and tw.a==d)
        tw.flat(F)
        lab.need(all(lab.reduced(g,d) for g in f.values()))
        if lab.extend(bd,f,d,tw) is None:return None
    records=options(lines,a,b) if guesses is None else [guesses]
    for choice in records:
        lab.need(len(choice)==len(lines))
        anchors=[]
        for L,ranks in zip(lines,choice):
            z=locate(L,a,b,fa,fb,ta,tb,ranks)
            if z is None:return None
            # The r-th A follows j B's iff each B with index < j
            # precedes it. Check this explicitly for every pair of marks.
            if any((j<ja)!=(ib<=i)
                   for i,ja in zip(pins(L.A,b),ranks[0])
                   for j,ib in zip(pins(L.B,a),ranks[1])):
                anchors=None
                break
            anchors.extend(z)
        if anchors is None:continue
        pinned=set()
        remain=F.copy()
        seeds=[fa.copy(),fb.copy()]
        possible=True
        for t,p,ga,gb in anchors:
            if t not in pinned:
                span=set(points(t))
                if not span<=remain:
                    possible=False
                    break
                remain-=span
                pinned.add(t)
            sk=lab.sides([t])
            for f,g,d,tw in [(seeds[0],ga,a,ta),(seeds[1],gb,b,tb)]:
                data=lab.extend(sk,{p:g},d,tw)
                if data is None or any(f.setdefault(v,w)!=w for v,w in data.items()):
                    possible=False
                    break
            if not possible:break
        if not possible:continue
        exposed=boundary(remain)
        ftuple=tuple({p:f[p] for p in exposed} for f in seeds)
        if commutators is None:
            T=lab.solve(remain,a,b,ftuple,ta)
        else:
            T=winding.solve(remain,b,ftuple,commutators,frame=frame)
        if T is None:continue
        T+=sorted(pinned)
        # Redundant physical readback. The proof implies these checks on every
        # successful extension after a valid rank guess.
        readings=[raw(T,a,b,*L[:4]) for L in lines]
        if any(x!=L or certificate(L,a,b,word)!=r
               for (x,word),L,r in zip(readings,lines,choice)):continue
        sk=lab.sides(T)
        if not all(lab.extend(sk,f,d,tw) is not None for f,d,tw in ((fa,a,ta),(fb,b,tb))):continue
        return T


def capped(cells,a,b,line):
    """One-sided feasibility when the region stops at t+1 on the right.

    Only the indicated vertical interval is open for continuations. Cells
    strictly left of this outer line must be tiled, and the tiles in the
    indicated interval may extend out to the right. Other rows stay closed.
    """
    F=set(cells)
    check_lines(F,a,b,(line,))
    lab.need(line.axis==0 and all(x<=line.t for x,y in F) and domain(F))
    lab.need(set(boundary(F)) and all(line.low<=y<line.high for x,y in F if x==line.t))
    lab.need(len(next(components(F)))==len(F))
    p=a*b
    t=line.t
    if not line.A or not line.B:
        # The other tile dimension can be much larger than the given
        # area. Reserve only the part of each forced tile left of t+1.
        y=line.low
        forced=[]
        for seq,h,w in [(line.A,a,b),(line.B,b,a)]:
            for phase in seq:
                d=(t-phase)%w
                if (d+1)*h>len(F):return
                left=set(points((t-d,y,d+1,h)))
                if not left<=F:return
                F-=left
                forced.append((t-d,y,w,h))
                y+=h
        T=tile(F,a,b)
        return None if T is None else forced+T
    T=t+p*(1+len(line.A)*len(line.B))
    # Continue to T, then terminate in the A-before-B shuffle at the actual ends.
    y=line.low
    for seq,h,w in [(line.A,a,b),(line.B,b,a)]:
        for phase in seq:
            end=T-(T-phase)%w+w
            F.update((x,v) for x in range(t+1,end) for v in range(y,y+h))
            y+=h
    result=solve(F,a,b,[line])
    return None if result is None else [t0 for t0 in result if t0[0]<=t]
