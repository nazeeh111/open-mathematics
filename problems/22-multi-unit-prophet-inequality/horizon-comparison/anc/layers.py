"""Rational certificates for Section 9. Python 3.10+, standard library.

Run 'python3 -I -B layers.py k n eps'. Here n>k is the last horizon
and eps is the permitted relative error of interpolation (e.g. 1/20).
Use --prefix to bound the all-horizon infimum independently of monotonicity.
Use --witness to print the finite law and the mixture of grid policies.
No floating point comparisons or optimizer outputs are trusted.
"""
from fractions import Fraction as F
from math import comb, prod
from functools import cache
import argparse

zero, one = F(0), F(1)


def benchmark(k, n, p):
    """Capped binomial mean and derivative, evaluated at a rational argument."""
    x, d = p.numerator, p.denominator
    y = d-x
    deficit = sum((k-i)*comb(n,i)*x**i*y**(n-i) for i in range(k))
    slope = sum(n*comb(n-1,i)*x**i*y**(n-1-i) for i in range(k))
    return k-F(deficit,d**n), F(slope,d**(n-1))


def mesh(k, n, eps):
    # A convenient grid for computation. The size theorem in the paper
    # uses a different grid. The lesser endpoint tangent is an upper
    # bound on B. Compare it with the chord at the tangent intersection.
    value = cache(lambda t: benchmark(k,n,t))
    todo = [(zero,one)]
    q, alpha = [], one
    while todo:
        l,r = todo.pop()
        a,s = value(l)
        b,t = value(r)
        assert s>t
        x = (b-t*r-a+s*l)/(s-t)
        assert l<x<r
        ratio = (a+(b-a)*(x-l)/(r-l))/(a+s*(x-l))
        if ratio >= 1-eps:
            alpha = min(alpha,ratio)
            q.append(r)
        else:
            mid = (l+r)/2
            todo.extend([(mid,r),(l,mid)])
    return q, [value(t)[0] for t in q], alpha


def response(k,n,q,b,weights):
    """Best response to a nonnegative layer vector, using Bellman's equation.

    Column j of the game pays the policy's coverage divided by B(q_j).
    The input need not be normalized. Save every action for a forward
    computation of the column payoffs independent of the value recursion.
    """
    ranks = [zero]+q
    h = [x/y for x,y in zip(weights,b,strict=True)]
    # Quantile value on each interval and integral through each knot.
    values = [sum(h[i:],zero) for i in range(len(q))]
    J = [zero]
    for i,v in enumerate(values):
        J.append(J[-1]+v*(ranks[i+1]-ranks[i]))
    v = [zero]*(k+1)
    action = []
    for _ in range(n):
        row = []
        new = [zero]
        for j in range(1,k+1):
            price = v[j]-v[j-1]
            i = sum(x>price for x in values)
            row.append(i)
            new.append(v[j]+J[i]-price*ranks[i])
        v = new
        action.append(tuple(row))
    policy = tuple(reversed(action))
    cover = payoffs(k,n,q,b,policy)
    assert dot(cover,weights)==v[k]
    return v[k], cover, policy


def payoffs(k,n,q,b,policy):
    ranks = [zero]+q
    freq = [zero]*len(ranks)
    live = [zero]*k+[one]
    assert len(policy)==n
    for row in policy:
        assert len(row)==k
        after = [zero]*(k+1)
        for j,i in enumerate(row,1):
            assert 0<=i<len(ranks)
            freq[i] += live[j]
            take = live[j]*ranks[i]
            after[j-1] += take
            after[j] += live[j]-take
        live = after
    return [sum((f*min(r,u) for f,r in zip(freq,ranks,strict=True)),zero)/y
            for u,y in zip(q,b,strict=True)]


def dot(x,y):
    return sum((a*b for a,b in zip(x,y,strict=True)),zero)


def solve(k,n,q,b):
    """Minimum mass of policies giving at least unit payoff in every column.

    A basic variable is either a policy or a surplus. inv is the inverse
    of the basis matrix. Lexicographic ratio tests break degeneracies.
    Only the final primal and dual certificates are needed for correctness.
    """
    s = len(q)
    base = tuple([(s,)*k]*n)  # take the first k
    c = payoffs(k,n,q,b,base)
    assert min(c)==c[0] and c[0]>0
    basis = [base]+[None]*(s-1)
    inv = [[one/c[0]]+[zero]*(s-1)]
    for i in range(1,s):
        row = [c[i]/c[0]]+[zero]*(s-1)
        row[i] = -one
        inv.append(row)
    while True:
        y = [sum(row,zero) for row in inv]
        assert min(y)>=0
        x = [sum((row[j] for row,p in zip(inv,basis,strict=True) if p is not None),zero)
             for j in range(s)]
        if min(x)<0:
            col = [zero]*s
            col[x.index(min(x))] = -one
            policy = None
        else:
            value,col,policy = response(k,n,q,b,x)
            if value<=one:
                total = sum(x,zero)
                assert total>0
                mix = [(mass/total,p) for p,mass in zip(basis,y,strict=True)
                       if p is not None and mass>0]
                return one/total,[t/total for t in x],mix
        direction = [dot(row,col) for row in inv]
        choices = [i for i,t in enumerate(direction) if t>0]
        pos = min(choices,key=lambda i:[a/direction[i] for a in [y[i]]+inv[i]])
        pivot = [a/direction[pos] for a in inv[pos]]
        for i in range(s):
            if i!=pos and direction[i]:
                inv[i] = [a-direction[i]*b0 for a,b0 in zip(inv[i],pivot,strict=True)]
        inv[pos] = pivot
        basis[pos] = policy


def verify(k,n,q,b,z,weights,mix):
    """Check an actual law against all Bellman actions and policies forward."""
    assert 0<z<=1 and sum(weights)==1 and min(weights)>=0
    assert sum(w for w,_ in mix)==1
    floor = [zero]*len(q)
    for w,p in mix:
        assert w>0
        costs = payoffs(k,n,q,b,p)
        floor = [x+w*y for x,y in zip(floor,costs,strict=True)]
    assert min(floor)>=z
    # Direct point masses of the upper witness, allowing ties.
    h = [x/y for x,y in zip(weights,b,strict=True)]
    law = [(sum(h[i:],zero),t-l) for i,(t,l) in enumerate(zip(q,[zero]+q[:-1],strict=True))]
    assert sum(p for _,p in law)==1 and dot(h,b)==1
    v = [zero]*(k+1)
    for _ in range(n):
        v = [zero]+[sum(p*max(v[j],a+v[j-1]) for a,p in law) for j in range(1,k+1)]
    assert v[k]==z
    return law


def bounds(k,n,eps,witness=False):
    q,b,alpha = mesh(k,n,eps)
    z,weights,mix = solve(k,n,q,b)
    law = verify(k,n,q,b,z,weights,mix)
    assert 1-eps<=alpha<=one
    if witness:
        print("Horizon",n,"law (reward, mass)",[(str(x),str(p)) for x,p in law])
        print("Ranks (index 0 means pass)",list(map(str,[zero]+q)))
        print("Mixture (mass, rows in time order, columns 1 through k)")
        for weight,policy in mix:
            print(str(weight),policy)
    return alpha*z,z,len(q)


def show(label,a,b):
    # Exact outward rounding, also when a and b are very long fractions.
    scale = 10**10
    def fmt(x):
        return f"{x//scale}.{x%scale:010}"
    print(label,fmt(int(a*scale)),fmt(-((-b*scale)//1)))


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k",type=int)
    parser.add_argument("n",type=int)
    parser.add_argument("eps",type=F)
    parser.add_argument("--prefix",action="store_true")
    parser.add_argument("--witness",action="store_true")
    args = parser.parse_args()
    k,n,eps = args.k,args.n,args.eps
    if not 1<=k<n or not 0<eps<1:
        parser.error("Need 1 <= k < n and 0 < eps < 1")
    a,b,s = bounds(k,n,eps,args.witness)
    print("Selections",k,"final horizon",n,"grid intervals",s)
    show("Finite horizon",a,b)
    r = prod(F(2*i,2*i+1) for i in range(n-k,n))
    lo,hi = r*a,b
    assert hi-lo <= 1-r+eps
    show("All horizons using monotonicity",lo,hi)
    if args.prefix:
        for t in range(k+1,n):
            x,y,_ = bounds(k,t,eps,args.witness)
            lo,hi = min(x,lo),min(y,hi)
        assert 0<=hi-lo<=1-r+eps
        show("All horizons using the finite prefix alone",lo,hi)


if __name__=="__main__":
    main()
