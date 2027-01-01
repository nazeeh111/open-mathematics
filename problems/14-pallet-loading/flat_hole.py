"""One rectangular hole in a disk. Explicit cell coordinates.

one_rectangle(F,a,b,(x,y,r,s)) returns a tile list or None. Require
2 <= a < b coprime, and either a=2 or b divides r or s. The specified
hole is absent from F, with all its one-cell collar present.
"""
from math import gcd

import labeled as lab
import winding
from stair_reader import H,V,append,points,boundary,components,domain
from labeled import need,extend,inverse,plus,Twist,difference


def check_instance(F,a,b,rect):
    need(type(a)==type(b)==int and 2<=a<b and gcd(a,b)==1)
    need(all(type(x)==type(y)==int for x,y in F))
    x,y,r,s=rect
    need(all(type(t)==int for t in rect) and r>0 and s>0)
    need(a==2 or r%b==0 or s%b==0,'outside the rectangular-hole theorem')
    need(2*(r+s)+4<=len(F),'collar')
    hole=set(points(rect))
    need(not F&hole)
    need(set(points((x-1,y-1,r+2,s+2)))-hole<=F)
    disk=F|hole
    need(len(next(components(disk)))==len(disk) and domain(disk))
    return disk,hole


def compressed(F,d,h,rect,outer,trace=None):
    """Only the two coordinate orders based at a turn of the outer contour."""
    bd=boundary(F|set(points(rect)))
    labels=set()
    turns=0
    for p,neighbors in bd.items():
        if len({q[0]==p[0] for q in neighbors})<2:continue
        turns+=1
        if turns>4*(len(F)//(d*h)):return
        dx,dy=rect[0]-p[0],rect[1]-p[1]
        labels.add(append(append(outer[p],H,dx,d),V,dy,d))
        labels.add(append(append(outer[p],V,dy,d),H,dx,d))
    if trace is not None:trace.append(('ordinary',d,len(labels)))
    yield from sorted(labels,key=lambda w:(len(w),w))


def conjugators(W,D,d,L):
    """Cyclically reduced target D, arbitrary period including two."""
    C=W
    P=()
    while len(C)>1 and C[0][0]==C[-1][0]:
        P=plus(P,C[:1],d)
        C=plus(C[1:],C[:1],d)
    if len(C)!=len(D):return
    right=inverse(P,d)
    g=()
    for k in range(L+len(P)+1):
        j=k%len(D)
        if D[j:]+D[:j]==C:
            f=plus(g,right,d)
            if len(f)<=L:yield f
        g=g+(D[j],)
    g=()
    for k in range(1,L+len(P)+1):
        j=(-k)%len(D)
        g=g+inverse((D[j],),d)
        if D[j:]+D[:j]==C:
            f=plus(g,right,d)
            if len(f)<=L:yield f


def cut(F,rect,d):
    x,y,r,s=rect
    if r%d==0 or s%d==0:return Twist(d)
    D=((H,r%d),(V,s%d),(H,(-r)%d),(V,(-s)%d))
    C={((x,j),(x+1,j)):-1 for i,k in F if i==x for j in (k,k+1) if j<=y}
    return Twist(d,D,C)


def choices(F,d,h,rect,bd,outer,inner,tw,trace):
    root=min(outer)
    origin=rect[:2]
    if tw.q:
        # A complete interval connecting the two contours has at most
        # floor(J/h) visible tiles in this group, with three letters each.
        known=extend(inner,{origin:()},d,tw)
        if known is None:return
        J,p,root=min((J,p,q) if p in inner else (J,q,p)
                     for p,q,_,J in intervals(F) if (p in inner)!=(q in inner))
        limit=len(known[p])+3*min(J//h,len(F)//(d*h))+len(tw.q)*abs(tw.segment(p,root))
        path=[root]
        p=min(outer[root])
        while p!=root:
            path.append(p)
            p=next(q for q in outer[p] if q!=path[-2])
        path.append(root)
        n=sum(tw.cost(p,q) for p,q in zip(path,path[1:]))
        if n==1:path.reverse()
        else:need(n==-1)
        W=()
        for p,q in zip(path,path[1:]):
            i=int(p[0]==q[0])
            W=append(W,i,q[i]-p[i],d)
        target=tuple((x-y)%d for x,y in zip(root,origin))
        for g in conjugators(W,tw.q,d,limit):
            if winding.abelian(g,d)!=target:continue
            f=extend(bd,{root:g,origin:()},d,tw)
            if f is not None:yield f
    else:
        known=extend(outer,{root:()},d)
        if known is None:return
        for g in compressed(F,d,h,rect,known,trace):
            data=extend(inner,{origin:g},d)
            if data is not None:yield known|data


def intervals(F):
    for p in sorted(F):
        for i in (H,V):
            u,v=1-i,i
            if (p[0]-u,p[1]-v) in F:continue
            q=p
            while q in F:q=q[0]+u,q[1]+v
            yield p,q,i,q[i]-p[i]


def requirements(lines,f,tw,h):
    """Length consumed by the reduced projection in one group."""
    d=tw.a
    inv=pow(h,-1,d)
    out=[]
    for p,q,i,J in lines:
        n=tw.segment(p,q)
        w=difference(f[p],plus(tw.power(-n),f[q],d),d)
        if sum(t for u,t in w if u!=i)%d:return
        k=h*sum((inv*t)%d for u,t in w if u==i)
        if k>J:return
        out.append(k)
    return out


def one_rectangle(cells,a,b,hole,trace=None):
    """Construct a tiling or return None. Raise ValueError outside the promise."""
    F=set(cells)
    hole=tuple(hole)
    G,missing=check_instance(F,a,b,hole)
    x,y,r,s=hole
    if len(F)%(a*b):return
    if r%b and s%b:
        return winding.one_rectangle(F,b,hole,trace)
    outer=boundary(G)
    inner=boundary(missing)
    bd=boundary(F)
    need(set(outer).isdisjoint(inner) and set(outer)|set(inner)==set(bd))
    ta,tb=cut(F,hole,a),cut(F,hole,b)
    lines=sorted(intervals(F),key=lambda x:((x[0] in outer)==(x[1] in outer),x[-1]))
    # Each uninterrupted interval is a sum of copies of a and b.
    inv=pow(a,-1,b)
    if any(J<a*((inv*J)%b) for _,_,_,J in lines):return

    def viable(d,h,tw):
        for f in choices(F,d,h,hole,bd,outer,inner,tw,trace):
            costs=requirements(lines,f,tw,h)
            if costs is not None:yield f,costs

    first=[]
    stream=viable(a,b,ta)
    for fb,cb in viable(b,a,tb):
        def current():
            yield from first
            for t in stream:
                first.append(t)
                yield t
        for fa,ca in current():
            if any((k:=J-x-y)<0 or k%(a*b)
                   for x,y,(_,_,_,J) in zip(ca,cb,lines)):continue
            if trace is not None:trace.append(('try',len(fa),len(fb)))
            answer=lab.solve(F,a,b,(fa,fb),ta)
            if answer is not None:return answer
        if not first:return
