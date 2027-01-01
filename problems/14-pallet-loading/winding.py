"""Commutator labelings on a region with holes for rectangles 2 by b, b odd."""
from itertools import product
from core import abelian,Frame,generator,axis,core,height
from labeled import Twist,Boundary,difference,points,boundary,sides,extend,plus,inverse,reduced,need
from stair_reader import H,V,append,domain,components


class WindingBoundary(Boundary):
    def __init__(self,F,b,fa,fb,ta,tb,frame=Frame()):
        self.a,self.b=2,b
        self.valid=False
        high={p:height(g,b,frame) for p,g in fb.items()}
        C=self.maximum=max(high.values())
        if not C:return
        picked=min(p for p,h in high.items() if h==C)
        self.flip=bool(fb[picked][-1][0])
        if self.flip:
            def swap(f):
                return {(y,x):tuple((1-d,r) for d,r in g) for (x,y),g in f.items()}
            fa,fb=swap(fa),swap(fb)
            high={(y,x):h for (x,y),h in high.items()}
            F={(y,x) for x,y in F}
            ta,tb=ta.transposed(),tb.transposed()
        self.F,self.fa,self.fb,self.ta,self.tb=F,fa,fb,ta,tb
        self.up,self.down=set(),set()
        for (x,y),h in high.items():
            if h!=C or fb[x,y][-1][0]!=H:continue
            l=x
            while high.get((l,y))==C:l-=1
            if (l,y) not in high or not l<x<l+b or (l+b,y) not in high:return
            if tb.move(fb[l,y],(l,y),(l+b,y))!=fb[l+b,y]:return
            upper=all((z,y-1) in F and (z,y) not in F for z in range(l,l+b))
            lower=all((z,y) in F and (z,y-1) not in F for z in range(l,l+b))
            if not upper and not lower:return
            (self.up if upper else self.down).add((l,y))
        self.valid=bool(self.up or self.down)

    def fits(self,x,top,low,ga,gb):
        b=self.b
        r=x+2*b
        if any(p not in self.F for p in points((x,low,2*b,b))):return False
        for i,j in self.fa:
            if not (x<=i<=r and low<=j<=top):continue
            if x<i<r and low<j<top:return False
            for g,t,f in [(ga,self.ta,self.fa),(gb,self.tb,self.fb)]:
                start=t.move(g,(x,top),(x,j))
                if t.move(start,(x,j),(i,j))!=f[i,j]:return False
        return True

    def stair(self,topslot,i,bottomslot,j):
        # a=2. Vertical sections are single blocks and horizontal shifts +/- b.
        b=self.b
        u,y=topslot
        v,z=bottomslot
        x0,xf=u-i*b,v-j*b
        if z>=y or (y-z)%b:return
        A=self.ta.move(self.fa[topslot],topslot,(x0,y))
        B=self.tb.move(self.fb[topslot],topslot,(x0,y))
        Aq=self.ta.move(self.fa[bottomslot],bottomslot,(xf,z))
        Bq=self.tb.move(self.fb[bottomslot],bottomslot,(xf,z))
        cur={(x0,A,B):None}
        for h in range(y,z,-b):
            if not cur:return
            nxt={}
            for (x,ga,gb),tail in cur.items():
                if not self.fits(x,h,h-b,ga,gb):continue
                aa=self.ta.move(ga,(x,h),(x,h-b))
                bb=self.tb.move(gb,(x,h),(x,h-b))
                here=((x,h-b,1),tail)
                if h-b==z:
                    if (x,aa,bb)==(xf,Aq,Bq):
                        out=[]
                        while here:
                            r,here=here
                            out.append(r)
                        return tuple(reversed(out))
                else:
                    for X in (x-b,x+b):
                        az=self.ta.move(aa,(x,h-b),(X,h-b))
                        bz=self.tb.move(bb,(x,h-b),(X,h-b))
                        nxt.setdefault((X,az,bz),here)
            cur=nxt


def solve(cells,b,labels,transport=None,trace=None,frame=Frame()):
    """Return a compatible tiling or None. Each label is a tuple of (axis,residue).

    transport=(ca,cb) uses positively oriented grid edges, unit cost per
    occurrence. Both groups use their commutator as the twist generator.
    """
    need(type(b)==int and b>=3 and b%2==1)
    F=set(cells)
    need(all(type(x)==type(y)==int for x,y in F))
    frame.check(b)
    ca,cb=transport if transport is not None else ({},{})
    ta,tb=Twist(2,generator(2),ca),Twist(b,generator(b,frame),cb)
    ta.flat(F);tb.flat(F)
    fa,fb=map(dict,labels)
    graph=boundary(F)
    need(set(fa)==set(fb)==set(graph))
    for m,f in [(2,fa),(b,fb)]:
        need(all(reduced(g,m) for g in f.values()))
    if len(F)%(2*b):return
    if not F:return []
    out=[]
    while F:
        graph=boundary(F)
        if extend(graph,fa,2,ta) is None or extend(graph,fb,b,tb) is None:return
        O=WindingBoundary(F,b,fa,fb,ta,tb,frame)
        if O.maximum==0:
            if trace is not None:trace.append(('core',len(F)))
            T=core(F,b,fa,fb,ta,tb,frame)
            if T is None:return
            out.extend(T)
            break
        move=next(O.choices(),None)
        if not move:return
        if trace is not None:trace.append((move[0],len(F)))
        boxes=move[2]
        sk=sides(boxes)
        old=set(fa)&set(sk)
        if not old:return
        for f,m,t in [(fa,2,ta),(fb,b,tb)]:
            e=extend(sk,{p:f[p] for p in old},m,t)
            if e is None:return
            f.update(e)
        for r in boxes:
            for p in points(r):
                if p not in F:return
                F.remove(p)
            out.append(r)
        keep=boundary(F)
        if not set(keep)<=set(fa):return
        fa,fb=({p:f[p] for p in keep} for f in (fa,fb))
    sk=sides(out)
    if extend(sk,labels[0],2,ta) is None or extend(sk,labels[1],b,tb) is None:return
    return out


def conjugators(W,d,L,D=None):
    """All f, length <= L, satisfying f W f^-1 = D."""
    if D is None:D=generator(d)
    if not D:
        need(d==2)
        if W:return
        yield ()
        for j in range(1,L+1):
            for s in [0,1]:yield tuple(((s+i)%2,1) for i in range(j))
        return
    C=W; U=()
    while len(C)>1 and C[0][0]==C[-1][0]:
        U=plus(U,C[:1],d)
        C=plus(C[1:],C[:1],d)
    if len(C)!=4:return
    k=next((i for i in range(4) if D[i:]+D[:i]==C),None)
    if k is None:return
    f=plus(D[:k],inverse(U,d),d)
    gen=D[:2] if d==2 else D
    # Choose a shortest representative along the translation orbit.
    # Length on a geodesic is convex, so a local minimum suffices.
    while True:
        near=min((f,plus(gen,f,d),plus(inverse(gen,d),f,d)),key=len)
        if len(near)>=len(f):break
        f=near
    if len(f)>L:return
    r=(L+len(f))//len(gen)
    for j in range(r+1):
        for s in ([1,-1] if j else [1]):
            z=plus((gen if s==1 else inverse(gen,d))*j,f,d)
            if len(z)<=L:yield z


def one_hole(region,b,hole,trace=None):
    """One isolated interior missing square."""
    return one_rectangle(region,b,(*hole,1,1),trace)


def one_rectangle(region,b,hole,trace=None):
    """An edge-connected disk minus a specified interior rectangular hole.

    The one-cell collar must belong to the region and neither hole dimension
    can be a multiple of b. Every choice of allowed size is handled uniformly.
    """
    need(type(b)==int and b>=3 and b%2==1)
    F=set(region)
    x,y,w,h=hole
    need(all(type(t)==int for t in hole) and all(type(i)==type(j)==int for i,j in F))
    need(w>0 and h>0 and w%b and h%b and 2*(w+h)+4<=len(F))
    missing=set(points(hole))
    collar=set(points((x-1,y-1,w+2,h+2)))-missing
    need(not F&missing and collar<=F)
    G=F|missing
    need(len(next(components(G)))==len(G) and domain(G))
    if len(F)%(2*b):return
    bd=boundary(F)
    outer=boundary(G)
    root=min(outer)
    dx,dy=w%b,h%b
    sx,sy=1 if dx%2 else -1,1 if dy%2 else -1
    e=sx*sy
    frame=Frame(dx if sx==1 else b-dx,dy if sy==1 else b-dy)
    origin=x+w*(sx<0),y+h*(sy<0)
    C={((x,k),(x+1,k)):-1 for k in {j+u for i,j in F if i==x for u in (0,1) if j+u<=y}}
    shifts=({u:e*v*(w%2)*(h%2) for u,v in C.items()},{u:e*v for u,v in C.items()})
    # Each full interval supplies a lower bound on the two types of incident counts.
    # Use the shortest interval between the two cycles first. It usually leaves
    # very few conjugators for either endpoint.
    intervals=[]
    for p in F:
        for k in (0,1):
            step=(1-k,k)
            if (p[0]-step[0],p[1]-step[1]) in F:continue
            q=p;length=0
            while q in F:
                q=q[0]+step[0],q[1]+step[1]
                length+=1
            if length%2 and length<b:return
            intervals.append((length,k,p,q))
    intervals.sort(key=lambda t:((t[2] in outer)==(t[3] in outer),t[0]))
    p,root=intervals[0][2:]
    if p in outer:p,root=root,p
    need(p not in outer and root in outer,'no crosscut')
    inner=p
    route=[root]
    p=min(outer[root])
    while p!=root:
        route.append(p)
        p=next(q for q in outer[p] if q!=route[-2])
    route.append(root)
    n=sum(C.get((p,q),0)-C.get((q,p),0) for p,q in zip(route,route[1:]))
    if n==1:route.reverse()
    else:need(n==-1)
    def requirements(f,d,tw):
        width=2*b//d
        inv=pow(width,-1,d)
        for length,k,p,q in intervals:
            r=tw.segment(p,q)
            w=difference(f[p],plus(tw.power(-r),f[q],d),d)
            if sum(x for axis,x in w if axis!=k)%d:return
            units=sum((inv*x)%d for axis,x in w if axis==k)*width
            if units>length:return
            yield units
    def boundary_choices(d):
        periodic=(d!=2 or w%2==h%2==1)
        G=generator(d,frame)
        tw=Twist(d,G,shifts[int(d==b)])
        W=()
        for p,q in zip(route,route[1:]):
            k=int(p[0]==q[0])
            W=append(W,k,q[k]-p[k],d)
        target=() if not periodic else G if e==1 else inverse(G,d)
        # The chosen reference path consists of one inner boundary arc and
        # a straight crosscut with at most three letters per visible tile.
        f0=extend({p:q for p,q in bd.items() if p not in outer},{origin:()},d,tw)
        if f0 is None:return
        goal=((root[0]-origin[0])%d,(root[1]-origin[1])%d)
        limit=len(f0[inner])+3*min(len(F)//(2*b),intervals[0][0]//(2*b//d))+4*abs(tw.segment(inner,root))
        for z in conjugators(W,d,limit,target):
            if abelian(z,d)!=goal:continue
            data=extend(bd,{origin:(),root:z},d,tw)
            if data is None:continue
            lens=tuple(requirements(data,d,tw))
            if len(lens)==len(intervals):yield data,lens
    first=None
    for fb,lb in boundary_choices(b):
        if first is None:first=list(boundary_choices(2))
        if not first:return
        for fa,la in first:
            if any((v:=intervals[k][0]-u-w)<0 or v%(2*b) for k,(u,w) in enumerate(zip(la,lb))):
                continue
            t=solve(F,b,(fa,fb),shifts,trace,frame)
            if t is not None:return t
