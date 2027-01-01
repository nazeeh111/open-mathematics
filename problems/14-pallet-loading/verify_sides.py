"""Test the cap against enumerating all shuffles and filling only the left side."""
from itertools import product,combinations
from collections import Counter
from audit_labeled import exact,shape,check
import interfaces as it
from stair_reader import domain
from random import Random
rng=Random(588750)
stats=Counter()


def direct(F,a,b,L):
    for Apos in combinations(range(len(L.A)+len(L.B)),len(L.A)):
        R=set(F)
        y=L.low
        i=j=0
        for k in range(len(L.A)+len(L.B)):
            if k in Apos:
                d=(L.t-L.A[i])%b; h=a
                i+=1
            else:
                d=(L.t-L.B[j])%a; h=b
                j+=1
            strip={(x,z) for x in range(L.t-d,L.t+1) for z in range(y,y+h)}
            if not strip<=R:break
            R-=strip
            y+=h
        else:
            if next(exact(R,a,b),None) is not None:return True
    return False


def test(a,b,width,H,U,V):
    F=set(product(range(width),range(H)))
    L=it.Line(0,width-1,0,H,U,V)
    yes=direct(F,a,b,L)
    T=it.capped(F,a,b,L)
    check((T is not None)==yes,(a,b,width,H,L,yes,T))
    if yes:
        check(F=={p for p in shape(T) if p[0]<width})
        check(it.raw(T,a,b,*L[:4])[0]==L)
        stats['positive']+=1
    else:stats['negative']+=1


def main():
    for a,b in [(2,3),(2,5),(3,4)]:
        for n,m in [(1,1),(1,2),(2,1),(0,1),(2,0)]:
            H=n*a+m*b
            for width in range(1,b+3):
                for q in range(2):
                    if q:U,V=(0,)*n,(0,)*m
                    else:U,V=tuple(rng.randrange(b) for _ in range(n)),tuple(rng.randrange(a) for _ in range(m))
                    test(a,b,width,H,U,V)
        print(a,b,dict(stats),flush=True)
    huge=(1<<600)+1
    for r in (0,1):
        F={(0,0),(0,1)}
        L=it.Line(0,0,0,2,(r,),())
        T=it.capped(F,2,huge,L)
        check(T==([(0,0,huge,2)] if r==0 else None))
        stats['600-bit overhang']+=1
    print('PASS',dict(stats))

if __name__=='__main__':main()
