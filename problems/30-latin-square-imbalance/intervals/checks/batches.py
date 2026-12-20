"""Exact checks of simultaneous block switches and biased permutation marginals."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import log2
from random import Random


def layouts(b, scale, k, g, rng):
    # Eight slots per two nested pairs. The host ranges for different
    # inner blocks are mutually disjoint.
    assert 2*k+2*g*scale <= b
    order = list(range(b))
    rng.shuffle(order)
    sigma = [0]*b
    for i in range(k):
        sigma[order[i]] = 1
        sigma[order[b-1-i]] = -1
    taus = []
    for u in range(g):
        tau = [0]*b
        for i in range(k+2*u*scale,k+(2*u+1)*scale):
            tau[order[i]] = 1
            tau[order[i+scale]] = -1
        taus.append(tau)
    def rank(flags, flip):
        rr = [0]*b
        for i,j in enumerate(order):
            idx = i
            if flip and sigma[j]:
                idx = b-1-i
            else:
                idx += scale*sum(f*t[j] for f,t in zip(flags,taus))
            rr[j]=idx
        assert sorted(rr)==list(range(b))
        return rr
    zero = (0,)*g
    one = (1,)*g
    base = [rank(zero,False),rank(one,True)]
    h = scale*7
    for flags in product([0,1],repeat=g):
        after = [rank(flags,False),rank([1-x for x in flags],True)]
        for i in range(b):
            assert sorted(f[i] for f in base)==sorted(f[i] for f in after)
        for i,j in combinations(range(b),2):
            sign = sum(f*(sigma[i]*t[j]+sigma[j]*t[i]) for f,t in zip(flags,taus))
            delta = sum(7*(abs(x[i]-x[j])-abs(y[i]-y[j])) for x,y in zip(after,base))
            assert delta == 2*h*sign
    # Subsets with either sign can be changed together in separate lists.
    for eps in product([-1,0,1],repeat=g):
        stock=Counter()
        new=Counter()
        for preferred in (-1,1):
            sel = [v==preferred for v in eps]
            for reverse,mult in ((preferred==-1,101),(preferred==1,100)):
                for a in (0,1):
                    stock[tuple(rank((a,)*g, bool(a)^reverse))]+=mult
                    new[tuple(rank([a^w for w in sel],bool(a)^reverse))]+=mult
        assert min(new.values())>=100 and sum(stock.values())==sum(new.values())
        for i,j in combinations(range(b),2):
            delta=sum((new[p]-stock[p])*7*abs(p[i]-p[j]) for p in stock.keys()|new.keys())
            assert delta == 2*h*sum(f*(sigma[i]*t[j]+sigma[j]*t[i]) for f,t in zip(eps,taus))


def matchings(L):
    if not L:
        yield {}
    else:
        i,*R=L
        for j in R:
            for m in matchings([r for r in R if r!=j]):
                yield m|{i:j,j:i}


def marginal(b):
    # Sum the actual probability of every outcome. No continuous approximation.
    sets = list(range(b))
    match = [m for bye in (sets if b%2 else [-1])
             for m in matchings([i for i in sets if i!=bye])]
    p = Fraction(b-b%2,b)
    theta = (b-1)**2/(b*p)
    # A nonsymmetric margin matrix of zero row and column sums.
    A = [[(int(i==j)-2*int((i+1)%b==j)+int((i+2)%b==j))
          for j in sets] for i in sets]
    # A hollow centered symmetric kernel with a nonconstant cyclic profile.
    K = [[int((i-j)%b in (1,b-1))*(b-1)-2*int(i!=j) for j in sets] for i in sets]
    assert all(sum(row)==0 for row in K)
    margins = [[0]*b for _ in sets]
    denom, lin, quad = 0,0,0
    d=32*b*b
    alpha = theta.numerator
    unit = theta.denominator*d
    for f in permutations(sets):
        for m in match:
            vals = [alpha*(A[i][f[i]]-A[i][f[j]]-A[j][f[i]]+A[j][f[j]])
                    for i,j in m.items() if i<j]
            prob=1
            for a in vals:
                assert abs(a)<unit
                prob*=unit+a
            for i,j in enumerate(f):
                margins[i][j]+=prob
            denom+=prob
            lin+=sum(vals)*K[f[0]][f[1]]
            quad+=prob*K[f[0]][f[1]]
    for i,j in product(sets,repeat=2):
        assert Fraction(margins[i][j],denom)==Fraction(1,b)+Fraction(A[i][j],d)
    assert lin==0
    assert abs(Fraction(quad,denom))<=Fraction(64*b*6*max(max(map(abs,r)) for r in K),d*d)
    return len(match)


def scales():
    for b in (15360,15361,61440):
        d=1
        widths=[101*b+1,101*b+2]
        w=next(x for x in widths if x%2)
        sizes=[]
        while d<=b//300:
            sizes.append(d)
            d*=2
        ordered=[(w*d,d) for d in sizes[::-1]]+[(2*d,d) for d in sizes[::-1]]+[(1,1)]
        assert all(ordered[k][0]>ordered[k+1][0] for k in range(len(ordered)-1))
        assert sum(s**.5 for _,s in ordered)<=10*b**.5
        assert ordered[-1][0]==1


if __name__=="__main__":
    r=Random(260308322)
    for args in [(10,1,2,3),(15,2,2,2),(22,3,1,3),(24,4,3,2)]:
        layouts(*args,r)
    print("All simultaneous signed subsets passed at four sizes, including idle labels.")
    for b in (4,5,6):
        print("Order",b,"exact margins and linear cancellation over",marginal(b),"matchings.")
    scales()
