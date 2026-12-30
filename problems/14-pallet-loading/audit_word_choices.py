"""Stress the two shortenings, independently evaluating words by letter erasure."""
from random import Random
from collections import Counter
from types import SimpleNamespace

from wide_masks import _Projection

rng = Random(5186137)
stats = Counter()


def reduce_letters(m,*words):
    # Small groups only. Expand the letters, unlike the production implementation.
    data = []
    for word in words:
        for key,power in word:
            for _ in range(power):
                data.append(key)
                if len(data)>=m and data[-m:]==[key]*m:
                    del data[-m:]
    ans = []
    for key in data:
        if ans and ans[-1][0]==key:
            key,n = ans.pop()
            ans.append((key,n+1))
        else:
            ans.append((key,1))
    return tuple(ans)


def inv(m,*words):
    return tuple((r,m-i) for W in reversed(words) for r,i in reversed(W))


def wt(m,*words):
    return sum(n for r,n in reduce_letters(m,*words))


def word(m,n):
    W = []
    for _ in range(n):
        i = rng.randrange(m)
        if W and W[-1][0]==i:
            i = (i+1)%m
        W.append((i,rng.randrange(1,m)))
    return tuple(W)


def longest(m,g,slots,reverse):
    chosen = ()
    for C,D in slots:
        w = D if reverse else C
        p = inv(m,w)
        if reverse:
            p = p[::-1]
        for i in range(len(chosen)+1,len(p)+1):
            if g[:i]==p[:i]:
                chosen = g[:i]
            else:
                break
    return chosen


def check_all(m,slots,g,h):
    assert (wt(m,h)-wt(m,g))%m==0
    for C,D in slots:
        l,r = word(m,1),word(m,1)
        for X,Y in (((),()),(l,r)):
            assert wt(m,X,C,h,D,Y)<=wt(m,X,C,g,D,Y),(m,C,D,g,h,X,Y)
            assert wt(m,inv(m,X,C,h,D,Y))<=wt(m,inv(m,X,C,g,D,Y))
            stats['directional costs'] += 2


def free(m):
    for n in range(1,42):
        g = word(m,n)
        i,j = rng.randrange(min(11,n)),rng.randrange(min(11,n))
        slots = [(inv(m,g[:i]),inv(m,g[n-j:]))]
        for t in range(3):
            slots.append((word(m,7),word(m,5)))
        I = longest(m,g,slots,False)
        J = longest(m,g[::-1],slots,True)[::-1]
        if len(I)+len(J)>=len(g)-2:
            stats['short'] += 1
            continue
        L,R = len(I)+1,len(g)-len(J)-1
        h = reduce_letters(m,g[:L],((0,wt(m,g[L:R])%m),),g[R:])
        check_all(m,slots,g,h)
        stats['free'] += 1


def cyclic(m):
    # Manufacture nontrivial root relations, then use the actual candidate reader.
    for j in range(15):
        R,T = word(m,4),word(m,3)
        V = word(m,rng.randrange(1,7))
        W = word(m,1)
        U = reduce_letters(m,V,W,inv(m,V),inv(m,W))
        if not U or U[0][0]==U[-1][0]:
            continue
        shift = rng.randrange(len(U))
        V = U[shift:]+U[:shift]
        a = reduce_letters(m,R,U,inv(m,R))
        b = reduce_letters(m,T,V,inv(m,T))
        test = _Projection.__new__(_Projection)
        test.U,test.V,test.m = a,b,m
        test.graph = SimpleNamespace(size=len(a)+len(b)+1)
        for z in (1,-1):
            rep = (U if z>0 else inv(m,U))*50
            g = reduce_letters(m,R,rep,U[:shift],inv(m,T))
            assert reduce_letters(m,a,g)==reduce_letters(m,g,b)
            shortest = [h for h in test._cycle(wt(m,g)%m)
                        if reduce_letters(m,a,h)==reduce_letters(m,h,b)
                        and (wt(m,h)-wt(m,g))%m==0]
            assert shortest
            if len(g)<=5*test.graph.size+7:
                continue
            h = next((h for h in reversed(shortest)
                      if g[:5]==h[:5] and g[-5:]==h[-5:]),None)
            assert h
            check_all(m,[(word(m,3),word(m,3)) for _ in range(3)],g,h)
            stats['cyclic'] += 1


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("enable assertions")
    for m in range(2,8):
        for _ in range(5):
            free(m)
        cyclic(m)
    print(dict(stats))
