"""Independent exact enumeration of compatible labelings including twisted holes."""
from collections import Counter
from itertools import chain,combinations,product
from random import Random
import labeled as lab

stats=Counter()
rng=Random(3860708)


def check(ok,why='disagreement'):
    if not ok:raise ArithmeticError(why)


def cells(t):
    x,y,w,h=t
    return {(i,j) for j in range(y,y+h) for i in range(x,x+w)}


def shape(tiles):
    return set().union(*(cells(t) for t in tiles))


def exact(F,a,b):
    if not F:
        yield ()
        return
    x,y=min(F,key=lambda p:(p[1],p[0]))
    for w,h in [(a,b),(b,a)]:
        t=(x,y,w,h)
        if cells(t)<=F:
            for T in exact(F-cells(t),a,b):yield (t,)+T


def contour(t):
    x,y,w,h=t
    return ([(x+i,y) for i in range(w)]+[(x+w,y+i) for i in range(h)]
           +[(x+w-i,y+h) for i in range(w)]+[(x,y+h-i) for i in range(h)])


def add(g,f,m):
    out=list(g)
    for d,r in f:
        if out and out[-1][0]==d:r+=out.pop()[1]
        if r%m:out.append((d,r%m))
    return tuple(out)


def neg(g):return tuple((d,-x) for d,x in g[::-1])


def transport(g,p,q,m,C,Q):
    n=C.get((p,q),0)-C.get((q,p),0)
    shift=Q if n>=0 else neg(Q)
    z=add((),shift*abs(n)+g,m)
    d=int(p[0]==q[0])
    return add(z,((d,q[d]-p[d]),),m)


def propagate(T,roots,m,C={},Q=()):
    work=list(T)
    z=dict(roots)
    while work:
        for i,t in enumerate(work):
            path=contour(t)
            k=next((i for i,p in enumerate(path) if p in z),None)
            if k is None:continue
            path=path[k:]+path[:k+1]
            for p,q in zip(path,path[1:]):
                v=transport(z[p],p,q,m,C,Q)
                if z.setdefault(q,v)!=v:return None
            work.pop(i);break
        else:return None
    return z


def run(F,a,b,fa,fb,C={},Q=(),tag='plain',witness=None):
    T=lab.solve(F,a,b,(fa,fb),lab.Twist(a,Q,C))
    if witness is None:
        possible=[t for t in exact(F,a,b)
                  if propagate(t,fa,a,C,Q) and propagate(t,fb,b)]
        truth=bool(possible)
    else:truth=bool(witness)
    check((T is not None)==truth,(tag,a,b,truth,F,fa,fb))
    if T is not None:
        check(len(T)*a*b==len(F) and shape(T)==F)
        check(propagate(T,fa,a,C,Q) and propagate(T,fb,b))
        stats['positives']+=1
    else:stats['negatives']+=1
    stats[tag]+=1


def induced(T,a,b,o,tag,negative=True,exact_check=True):
    F=shape(T)
    bd=lab.boundary(F)
    fa=propagate(T,{o:()},a)
    fb=propagate(T,{o:()},b)
    check(fa and fb,(tag,T,o))
    f={p:fa[p] for p in bd}
    g={p:fb[p] for p in bd}
    run(F,a,b,f,g,tag=tag,witness=None if exact_check else True)
    if not negative:return
    # Change the entire inner boundary by a commutator.
    for m in [a,b]:
        unused=set(bd)
        p=min(unused)
        todo=[p]
        while todo:
            u=todo.pop()
            if u in unused:
                unused.remove(u)
                todo.extend(bd[u])
        if not unused:return
        K=((0,1),(1,1),(0,m-1),(1,m-1))
        FF,GG=f.copy(),g.copy()
        target=FF if m==a else GG
        for z in unused:target[z]=add(K,target[z],m)
        run(F,a,b,FF,GG,tag='altered inner cycle')


def annulus(a,b,turn=False):
    # A rectangular frame with a central hole.
    T=[(0,0,b,a),(b,0,b,a),(0,a+b,b,a),(b,a+b,b,a),
       (0,a,a,b),(2*b-a,a,a,b)]
    # Central hole width 2b-2a, height b. Choose b so 2b is nonzero mod a.
    if turn:T=[(y,x,h,w) for x,y,w,h in T]
    F=shape(T)
    bd=lab.boundary(F)
    origin=(0,0)
    # Cut one row of cells below the hole, giving one exposed edge per column.
    C={((a,y),(a+1,y)):1 for y in range(a+1)}
    if turn:C={((y,x),(v,u)):n for ((x,y),(u,v)),n in C.items()}
    # A clockwise path on the tile skeleton from the outside roots crosses once.
    perim=[]
    pts=[origin,(2*b,0),(2*b,b+2*a),(0,b+2*a),origin]
    if turn:pts=[(y,x) for x,y in pts]
    for s,t in zip(pts,pts[1:]):
        x,y=s;u,v=t
        d=int(y!=v)
        perim.append((d,t[d]-s[d]))
    word=add((),tuple(perim),a)
    Q=add((),neg(word),a)
    check(bool(Q))
    f=propagate(T,{origin:()},a,C,Q)
    g=propagate(T,{origin:()},b)
    check(f and g,(a,b,turn,C,Q))
    fa,fb=({p:t[p] for p in bd} for t in (f,g))
    for root in ((),((0,1),(1,a-1))):
        G=add(add(root,Q,a),neg(root),a)
        FF={p:add(root,z,a) for p,z in fa.items()}
        run(F,a,b,FF,fb,C,G,tag='twisted annulus')
        run(F,a,b,FF,fb,C,(),tag='inconsistent transport')
    print('Twisted',a,b,turn,'winding',Q,flush=True)


def main():
    for a,b in [(2,3),(3,4),(3,5),(4,5),(5,7)]:
        for orientation in [(a,b),(b,a)]:
            w,h=orientation
            for n,m in [(3,3),(4,4),(5,4)]:
                for holes in [[(1,1)],[(1,1),(2,2)],[(1,1),(1,2)]]:
                    if any(i==n-1 or j==m-1 for i,j in holes):continue
                    T=[(w*i,h*j,w,h) for i in range(n) for j in range(m) if (i,j) not in holes]
                    induced(T,a,b,(0,0),'ordinary holes')
        print('Global',a,b,dict(stats),flush=True)
    for a,b in [(3,4),(3,5),(4,5),(5,7)]:
        annulus(a,b)
        annulus(a,b,True)
    print('PASS',dict(stats))


if __name__=='__main__':main()
