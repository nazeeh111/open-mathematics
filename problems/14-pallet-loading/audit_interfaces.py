from interfaces import *
from audit_labeled import exact,shape,check
from collections import Counter
from itertools import combinations,product
import math

stats=Counter()


def test(F,a,b,which):
    Ts=list(exact(F,a,b))
    check(Ts)
    requests={}
    for T in Ts:
        for lines in which:
            reads=[raw(T,a,b,*L) for L in lines]
            key=tuple(x[0] for x in reads)
            cert=tuple(certificate(x,a,b,w) for x,w in reads)
            requests.setdefault(key,set()).add(cert)
    for key,successes in requests.items():
        known=solve(F,a,b,key)
        check(known and shape(known)==F)
        stats['positive lists']+=1
        for c in options(key,a,b):
            Y=solve(F,a,b,key,c)
            if Y is not None:
                check(shape(Y)==F and len(Y)*a*b==len(F))
                check(tuple(certificate(*[r[0],a,b,r[1]]) for r in (raw(Y,a,b,*x[:4]) for x in key))==c)
                stats['legitimate ranks']+=1
            else:stats['rejected ranks']+=1
            check((Y is not None)==(c in successes),(key,c,successes))


def obstruction(a,b):
    W=a+b
    H=2*a*b
    F=set(product(range(W),range(H)))
    t=b+1
    L=Line(0,t,0,H,(a,)*b,(b%a,)*a)
    got=set()
    for c in options((L,),a,b):
        Y=solve(F,a,b,[L],c)
        if Y is not None:got.add(raw(Y,a,b,*L[:4])[1])
    expected={'A'*b+'B'*a,'B'*a+'A'*b}
    check(got==expected,(a,b,got))
    print('Extreme shuffles',a,b,sorted(got))
    if (a,b)==(2,3):
        brute=set()
        for T in exact(F,a,b):
            z,w=raw(T,a,b,*L[:4])
            if z==L:brute.add(w)
        check(brute==expected)
        stats['explicit shuffles excluded']+=math.comb(a+b,b)-len(brute)


def main():
    for a,b in [(2,3),(2,5),(3,4),(4,5)]:obstruction(a,b)
    F=set(product(range(6),range(6)))
    L=Line(0,2,0,6,(1,1,1),())
    check(solve(F,2,3,[L]) is None)
    for a,b,W,Ht in [(2,3,5,6),(2,3,6,6),(2,3,6,9),(2,3,5,12),(3,4,7,12)]:
        F=set(product(range(W),range(Ht)))
        lines=[[(0,t,0,Ht)] for t in range(W)]+[[(1,t,0,W)] for t in range(Ht)]
        lines+=[[(0,W//2,0,Ht),(1,Ht//2,0,W)]]
        test(F,a,b,lines)
        print('Tested',a,b,W,Ht,dict(stats),flush=True)
    print('PASS',dict(stats))

if __name__=='__main__':main()
