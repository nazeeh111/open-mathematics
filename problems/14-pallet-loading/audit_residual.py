"""Generate, independently label and retile regions at core height zero."""
from collections import Counter
from itertools import product
from random import Random
from audit_labeled import shape,check,propagate
from audit_core import windmill
from labeled import boundary,extend,Twist,sides,append,plus,inverse
from winding import solve
from core import generator,height,Charts,connected

stats=Counter()
rng=Random(3860407)


def twists(F,b,holes):
    C=Counter()
    for x,y in holes:
        for j in {k+u for i,k in F if i==x for u in (0,1) if k+u<=y}:
            C[(x,j),(x+1,j)]-=1 if b>2 else 1-2*((x+y)%2)
    return C


def audit(T,b,holes=(),origin=(0,0),froot=None,tag='generated'):
    F=shape(T)
    if len(F)!=2*b*len(T):return False
    graph=sides(T)
    if origin not in graph:return False
    labels=[]
    shifts=[]
    bd=boundary(F)
    for m in [2,b]:
        C=twists(F,m,holes)
        tw=Twist(m,generator(m),C)
        orig=() if froot is None else froot[m]
        f=propagate(T,{origin:orig},m,C,generator(m))
        if f is None:return False
        if m==b and max(height(f[v],m) for v in bd)>0:return False
        L={p:f[p] for p in bd}
        # Independent gauge transformations with identical winding numbers.
        vertices={v for x,y in F for v in [(x,y),(x+1,y),(x,y+1),(x+1,y+1)]}
        gauges={p:rng.choice((0,0,0,0,0,0,1,-1)) for p in sorted(vertices)}
        edges=set()
        for x,y in F:
            edges.update([((x,y),(x+1,y)),((x,y+1),(x+1,y+1)),((x,y),(x,y+1)),((x+1,y),(x+1,y+1))])
        for p,q in edges:C[p,q]+=gauges[q]-gauges[p]
        L={p:plus(tw.power(gauges[p]),g,m) for p,g in L.items()}
        check(propagate(T,L,m,C,generator(m)) is not None)
        labels.append(L);shifts.append(C)
    trace=[]
    ans=solve(F,b,labels,shifts,trace)
    check(ans is not None,(tag,b,origin,T,trace,holes))
    check(shape(ans)==F and len(ans)==len(T) and trace==[('core',len(F))],trace)
    for m,L,C in zip((2,b),labels,shifts):
        check(propagate(ans,L,m,C,generator(m)) is not None)
    stats[tag]+=1
    stats['tiles']+=len(T)
    stats['retiled']+=int(set(ans)!=set(T))
    stats['pinch vertices']+=sum(len(adj)==4 for adj in bd.values())
    return True


def train(b,k):
    base=windmill(b)
    T=[(3*i*b+x,y,w,h) for i in range(k) for x,y,w,h in base]
    for i in range(k-1):
        T.extend(((3*i+2)*b+1+2*j,0,2,b) for j in range((b-1)//2))
    return T,[((3*i+1)*b,b) for i in range(k)]


def random_surface(b,w,h):
    Z={(x,y):y%2 for x in range(w+1) for y in range(h+1)}
    for _ in range(w*h*8):
        i,j=rng.randrange(w+1),rng.randrange(h+1)
        nb={Z[p] for p in [(i-1,j-1),(i-1,j+1),(i+1,j-1),(i+1,j+1)] if p in Z}
        if len(nb)==1:Z[i,j]=2*nb.pop()-Z[i,j]
    T=[]
    for i,j in product(range(w),range(h)):
        if (i,j)!=(0,0) and rng.randrange(4)==0:continue
        P=[(i,j),(i+1,j),(i+1,j+1),(i,j+1)]
        W=[-Z[u]-Z[v] for u,v in zip(P,P[1:]+P[:1])]
        bot,r,t,l=[x//2%2^(k%2) for k,x in enumerate(W)]
        if i==j==0:origin=l,bot
        if l==r:
            T.extend((i*b+l,j*b+bot+2*z,b,2) for z in range((b+t-bot)//2))
        else:
            check(bot==t)
            T.extend((i*b+l+2*z,j*b+bot,2,b) for z in range((b+r-l)//2))
    if len(list(connected(shape(T))))>1:return False
    idx={(0,0):0,(1,0):1,(1,1):2,(0,1):3}[origin]
    g={m:generator(m)[:idx] for m in [2,b]}
    return audit(T,b,origin=origin,froot=g)


def main():
    for b in (3,5,7,9):
        for n in (1,2,3,5):
            T,holes=train(b,n)
            check(audit(T,b,holes,tag='several punctures'),(b,n,'test generation'))
            st=[(y,x,h,w) for x,y,w,h in T]
            # Reflection preserves the hole orientation when traversed counterclockwise.
            check(audit(st,b,[(y,x) for x,y in holes],tag='transposed punctures'))
        print('Multiholes',b,dict(stats),flush=True)
        for _ in range(48):
            if not random_surface(b,rng.randrange(2,6),rng.randrange(2,6)):
                stats['skipped disconnected or incompatible samples']+=1
        print('Generated',b,dict(stats),flush=True)
    print('PASS',dict(stats))


if __name__=='__main__':main()
