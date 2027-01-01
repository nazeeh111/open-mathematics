"""Direct tiling and word oracles for flat_hole.py."""
from itertools import product
from random import Random
from collections import Counter,defaultdict
from audit_labeled import check,cells,shape,exact,propagate,neg,add
import flat_hole as fh
from stair_reader import boundary

stats=Counter()
rng=Random(974238)


def test(F,a,b,R,positive=False,tag='enumerated'):
    if positive:
        good=True
    else:
        good=next(exact(F,a,b),None) is not None
    trace=[]
    T=fh.one_rectangle(F,a,b,R,trace)
    check((T is not None)==good,(a,b,R,good,trace,F))
    stats[tag]+=1
    if not good:
        stats['no']+=1
        stats['no after labeled test']+=int(any(x[0]=='try' for x in trace))
        return
    check(shape(T)==F and len(T)*a*b==len(F))
    stats['yes']+=1
    stats['tiles']+=len(T)
    x,y,r,s=R
    o=min(boundary(F|cells(R)))
    for d,h in ((a,b),(b,a)):
        if r%d==0 or s%d==0:
            f=propagate(T,{o:()},d)
            check(f is not None)
            bd=boundary(F|cells(R))
            external={p:f[p] for p in bd}
            check(f[x,y] in fh.compressed(F,d,h,R,external))
            stats['ordinary contours']+=1
        else:
            Q=add((),((0,r),(1,s),(0,-r),(1,-s)),d)
            C={((x,j),(x+1,j)):-1 for i,k in F if i==x for j in (k,k+1) if j<=y}
            f=propagate(T,{(x,y):()},d,C,Q)
            check(f is not None)
            stats['nonempty contour']+=1
    for event in trace:
        if event[0]=='ordinary':
            _,d,k=event
            check(k<=8*len(T))
    stats['labeled trials on yes']+=sum(x[0]=='try' for x in trace)


def legal(x,a,b):
    return any((x-a*i)%b==0 for i in range(x//a+1))


def small():
    for a,b in [(2,3),(2,5),(3,4),(3,5),(4,5),(5,7)]:
        pool=defaultdict(list)
        walls=sorted({1,a,b,a+b,2*a,2*b})
        for r,s in product(range(1,b+3),repeat=2):
            if r%b and s%b:continue
            for x,y,u,v in product(walls,repeat=4):
                W,H=x+r+u,y+s+v
                if (W*H-r*s)%(a*b) or W*H-r*s>16*a*b:continue
                key=(all(legal(w,a,b) for w in (x,y,u,v,W,H)),
                     bool(r%a and s%a),bool(r%b))
                pool[key].append((W,H,(x,y,r,s)))
        for key,arr in pool.items():
            for W,H,R in rng.sample(arr,min(18,len(arr))):
                F=cells((0,0,W,H))-cells(R)
                test(F,a,b,R)
        print('Small',a,b,dict(stats),flush=True)


def irregular():
    for a,b in [(2,3),(2,5),(3,4),(3,5),(4,5),(5,7),(5,8),(6,7)]:
        for W,H,R in [(3*b,3*a,(b,a,b,a)),(2*b,b+2*a,(a,a,2*(b-a),b))]:
            F=cells((0,0,W,H))-cells(R)
            for extra in [[],[(-a,0,a,b),(W,H-b,a,b),(0,-a,b,a)]]:
                G=F|shape(extra)
                for swap in [False,True]:
                    x,y,r,s=R
                    I=(y,x,s,r) if swap else R
                    U={(j,i) if swap else (i,j) for i,j in G}
                    scale=(1<<170)-1
                    V={(i+scale,j-scale) for i,j in U}
                    box=(I[0]+scale,I[1]-scale,*I[2:])
                    test(V,a,b,box,tag='translated and irregular')
        print('Extra',a,b,dict(stats),flush=True)


def conjugacy():
    for d in (2,3,4,5,6):
        allwords=[()];level=[()]
        for _ in range(3):
            level=[w+((i,x),) for w in level for i in range(2)
                   for x in range(1,d) if not w or i!=w[-1][0]]
            allwords+=level
        for r,s in product(range(1,d),repeat=2):
            D=add((),((0,r),(1,s),(0,-r),(1,-s)),d)
            conjs=defaultdict(set)
            for z in allwords:
                conjs[add((),neg(z)+D+z,d)].add(z)
            for W,sol in conjs.items():
                found=set(fh.conjugators(W,D,d,3))
                check(found==sol,(d,D,W,sol,found))
                stats['bounded conjugacy']+=1
            check(not list(fh.conjugators((),D,d,3)))


def main():
    conjugacy()
    small()
    irregular()
    print('PASS',dict(stats))


if __name__=='__main__':main()
