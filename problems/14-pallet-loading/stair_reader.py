"""Uniform transposed-rectangle algorithm. Integer grid cells use their lower left point.

tile(cells,a,b) -> list of (x,y,w,h) or None. Require a,b coprime and 2 <= a < b.
It is polynomial in the explicit area. No ambiguity about point contacts.
The functions below also support independent testing of candidate stair choices.
"""
from math import gcd

H,V=0,1
DIRECTIONS=((1,0),(-1,0),(0,1),(0,-1))


def require(test,why):
    if not test:raise ValueError(why)


def append(g,d,x,m):
    x%=m
    if not x:return g
    if g and g[-1][0]==d:
        x=(g[-1][1]+x)%m
        g=g[:-1]
    return g+((d,x),) if x else g


def difference(g,f,m):
    result=tuple((d,m-x) for d,x in reversed(g))
    for d,x in f:
        result=append(result,d,x,m)
    return result


def level(g,d):
    """Busemann level of the coset g⟨d⟩ on the ray of repeated residues one."""
    w=g[:-1] if g and g[-1][0]==d else g
    if not w:return int(d==V)
    if w[0][0]==V:return 1+len(w)
    matched=0
    for _,x in w:
        if x!=1:break
        matched+=1
    return len(w)-2*matched


def height(g):
    return min(level(g,H),level(g,V))


def points(rect):
    x,y,w,h=rect
    return ((i,j) for i in range(x,x+w) for j in range(y,y+h))


def components(F):
    rest=set(F)
    while rest:
        r=rest.pop()
        comp={r}
        todo=[r]
        while todo:
            x,y=todo.pop()
            for i,j in DIRECTIONS:
                v=x+i,y+j
                if v in rest:
                    rest.remove(v)
                    comp.add(v)
                    todo.append(v)
        yield comp


def boundary(F):
    """Undirected edges of the outer or inner boundary of a grid region."""
    out={}
    for x,y in F:
        for i,j in DIRECTIONS:
            if (x+i,y+j) in F:continue
            p=x+(i==1),y+(j==1)
            q=p[0]+abs(j),p[1]+abs(i)
            out.setdefault(p,[]).append(q)
            out.setdefault(q,[]).append(p)
    return out


def domain(F):
    """Check the global complement, compressing entire vacant rows and columns."""
    if not F:return True
    def ranks(values):
        stops={j for i in values for j in (i,i+1)}
        return {v:k+1 for k,v in enumerate(sorted(stops))}
    xs,ys=map(ranks,zip(*F))
    occupied={(xs[x],ys[y]) for x,y in F}
    rest={(x,y) for x in range(len(xs)+1) for y in range(len(ys)+1)}-occupied
    return len(next(components(rest)))==len(rest)


def labeling(graph,m,origin):
    labels={origin:()}
    todo=[origin]
    while todo:
        p=todo.pop()
        x,y=p
        for q in graph[p]:
            d=int(q[0]==x)
            g=append(labels[p],d,q[d]-p[d],m)
            if q in labels:
                if labels[q]!=g:return None
            else:
                labels[q]=g
                todo.append(q)
    return labels if len(labels)==len(graph) else None


class Boundary:
    """A fresh connected component with the maximal direction made horizontal."""
    def __init__(self,F,a,b,origin=None):
        self.a,self.b=a,b
        graph=boundary(F)
        origin=origin if origin is not None else min(graph)
        self.origin=origin
        self.fa=fa=labeling(graph,a,origin)
        self.fb=fb=labeling(graph,b,origin)
        self.valid=False
        if fa is None or fb is None:return
        high={p:height(g) for p,g in fb.items()}
        C=self.maximum=max(high.values())
        self.flip=bool(C%2)
        if self.flip:
            def swap(f):
                return {(y,x):tuple((1-d,u) for d,u in g) for (x,y),g in f.items()}
            self.fa,self.fb=fa,fb=swap(fa),swap(fb)
            high={(y,x):h for (x,y),h in high.items()}
            F={(y,x) for x,y in F}
        self.F=F
        self.up=set()
        self.down=set()
        # The b-grid slot containing each maximal boundary vertex.
        for (x,y),h in high.items():
            if h!=C:continue
            l=x
            while (l,y) in high and high[l,y]==C:l-=1
            if (l,y) not in high or not l<x<l+b or (l+b,y) not in high:return
            if fb[l,y]!=fb[l+b,y]:return
            upper=all((z,y-1) in F and (z,y) not in F for z in range(l,l+b))
            lower=all((z,y) in F and (z,y-1) not in F for z in range(l,l+b))
            if not upper and not lower:return
            (self.up if upper else self.down).add((l,y))
        self.valid=bool(self.up or self.down)

    def undo(self,r):
        x,y,w,h=r
        return (y,x,h,w) if self.flip else r

    def fits(self,x,top,low,ga,gb):
        """Boundary agreement along every side of the proposed section."""
        a,b=self.a,self.b
        right=x+a*b
        for i in range(x,right):
            for j in range(low,top):
                if (i,j) not in self.F:return False
        for v,label in self.fa.items():
            i,j=v
            if x<=i<=right and low<=j<=top:
                if i!=x and i!=right and j!=low and j!=top:return False
                for m,g,f in [(a,ga,label),(b,gb,self.fb[v])]:
                    vpred=append(g,V,j-top,m)
                    pred=append(vpred,H,i-x,m)
                    if pred!=f:return False
        return True

    def stair(self,topslot,i,bottomslot,j):
        """Find a candidate by layered reachability, returning sections from the top.

        Section fields are left x, bottom y, number of blocks. An ab by b block
        means b copies of the tile a by b placed horizontally next to one another.
        """
        a,b=self.a,self.b
        u,y=topslot
        v,z=bottomslot
        x0=u-i*b
        xf=v-j*b
        if z>=y or (y-z)%b or self.fb[topslot]!=self.fb[bottomslot]:return
        g=append(self.fa[topslot],H,-i*b,a)
        target=append(self.fa[bottomslot],H,-j*b,a)
        word=difference(g,target,a)
        if not word or word[0][0]!=V or word[-1][0]!=V:return
        inv=pow(b,-1,a)
        if b*sum((-r*inv)%a for d,r in word if d==V)!=y-z:return
        pos={x0:None}
        for idx,(d,r) in enumerate(word):
            if d==V:
                k=(-r*inv)%a
                low=y-k*b
                pos={x:((x,low,k),tail) for x,tail in pos.items()
                     if self.fits(x,y,low,g,self.fb[topslot])}
                y=low
            else:
                k=(r*inv)%a
                new={}
                for x,tail in pos.items():
                    for shift in (k,k-a):
                        new.setdefault(x+b*shift,tail)
                pos=new
            if not pos:return
            g=append(g,d,r,a)
        if xf in pos:
            tail=pos[xf]
            seq=[]
            while tail:
                sec,tail=tail
                seq.append(sec)
            return tuple(reversed(seq))

    def stairs(self,u):
        """Iterate the feasible endpoint choices for one upper slot."""
        a,b=self.a,self.b
        for v in sorted(self.down):
            for i in range(a):
                for j in range(a):
                    path=self.stair(u,i,v,j)
                    if path:yield path,v

    def choices(self,exhaust=False):
        if not self.valid:return
        a,b=self.a,self.b
        slots=self.up or self.down
        for u in sorted(slots):
            x,y=u
            emitted=False
            if self.up:
                for path,v in self.stairs(u):
                    l=path[0][0]
                    yield 'stair',u,tuple(self.undo((l+t*a,y-b,a,b)) for t in range(b)),path
                    emitted=True
                    if not exhaust:return
            if not emitted:
                rect=self.undo((x,y-a if self.up else y,b,a))
                yield ('top' if self.up else 'bottom'),u,(rect,),()
            if not exhaust:return


def tile(cells,a,b):
    """Return a tiling, or None. Raise ValueError on invalid inputs or a hole."""
    require(type(a) is int and type(b) is int and 2<=a<b and gcd(a,b)==1,'tile sizes')
    F=set(cells)
    require(all(type(x) is int and type(y) is int for x,y in F),'integral grid')
    require(domain(F),'holes')
    todo=list(components(F))
    out=[]
    while todo:
        region=todo.pop()
        if len(region)%(a*b):return None
        B=Boundary(region,a,b)
        action=next(B.choices(),None)
        if not action:return None
        for t in action[2]:
            for p in points(t):
                if p not in region:return None
                region.remove(p)
            out.append(t)
        todo.extend(components(region))
    return out
