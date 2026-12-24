"""Rational enclosures for the limiting Poisson comparison.
The search for an inverse may use floating point. Every resulting
bracket used by the bound is tested with integers.
"""
from fractions import Fraction as Q
from math import factorial, isqrt, log

if not __debug__:
    raise SystemExit("enable assertions")

P = 1 << 64
Z = 1 << 112
OUT = 10**12


def ceil(a, b):
    assert b > 0
    return -(-a//b)


def log_small(n, d):
    # d <= n <= 2d. The omitted positive series is at most its
    # first term divided by 1-(1/3)^2.
    assert d <= n <= 2*d
    a, b = n-d, n+d
    x, y = a, b
    lower = 0
    for i in range(32):
        lower += (2*Z*x)//((2*i+1)*y)
        x, y = x*a*a, y*b*b
    return lower, lower+32+ceil(18*Z*x, 8*65*y)


LOG2 = log_small(2,1)


def negative_log(n, d):
    assert 0 < n <= d
    j = 0
    while n*2 <= d:
        n *= 2
        j += 1
    u, v = log_small(d,n)
    return j*LOG2[0]+u, j*LOG2[1]+v


def majorant(K):
    # Stop-loss values rounded upward. The grid-valued law has
    # piecewise affine stop-loss, hence dominates the original law.
    calls = [P//4]
    L = 1 << 43
    for i in range(1,K):
        a, b = 0., 1.
        for _ in range(52):
            x = (a+b)/2
            if 1-x+x*log(x) < i/K:
                b = x
            else:
                a = x
        t = int(L*b)+2
        assert 0 < t < L
        assert K*t*(Z+negative_log(t,L)[0]) >= (K-i)*L*Z
        assert K*t <= (K-i)*L
        # At the root r the exact call is r*(1-i/K)/2-r^2/4,
        # increasing up to 1-i/K.
        calls.append(ceil(P*t*(2*L*(K-i)-K*t), 4*L*L*K))
    calls.append(0)
    tails = [P]+[K*(x-y) for x,y in zip(calls,calls[1:])]+[0]
    q = [x-y for x,y in zip(tails,tails[1:])]
    assert min(q)>=0 and sum(q)==P
    assert sum(j*x for j,x in enumerate(q))*4==P*K
    return q


def packed(a, size):
    return int.from_bytes(b"".join(x.to_bytes(size,"little") for x in a), "little")


def unpacked(a, n, size):
    raw = (a % (1 << (8*size*n))).to_bytes(n*size,"little")
    return [int.from_bytes(raw[i:i+size],"little") for i in range(0,len(raw),size)]


def tables(q, N, I):
    size = 18
    step = packed(q,size)
    row = [P]+[0]*N
    table = []
    for i in range(I+1):
        s = m = 0
        records = []
        for j,f in enumerate(row):
            s += f
            m += f*j
            records.append((s,m))
        table.append(records)
        # Each coefficient of this convolution is bounded by
        # max(row) times sum(q). No carry between packed entries.
        assert max(row)*P < 1 << (8*size)
        row = [ceil(v,P) for v in unpacked(packed(row,size)*step,N+1,size)]
    return table


def grid(K, d, I, lower, upper):
    N = K*upper//(4*d)
    table = tables(majorant(K),N,I)
    best = (0,0)
    outside = (0,0)
    for z in range(lower,upper+1):
        n = K*z//(4*d)
        weight = factorial(I)*d**I
        total = pay = 0
        for i,line in enumerate(table):
            total += weight
            c,u = line[n]
            pay += weight*(K*z*c-4*d*u)
            if i<I:
                weight, r = divmod(weight*z,d*(i+1))
                assert not r
        tail = ceil(weight*z*(I+2),(I+1)*(d*(I+2)-z))
        pay += tail*K*z*P
        # Mean <= pay/(total*4*d*K*P). Divide by sqrt(z/d).
        den = total*4*d*K*P
        bound = 1+isqrt((pay*OUT)**2*d//(den*den*z))
        best = max(best,(bound,z))
        if z <= 9*d//5+1 or z >= 21*d//10:
            outside = max(outside,(bound,z))
    # e^x sqrt(x) has second derivative <= 2 e^x sqrt(x).
    assert d>=64 and 16*lower>=5*d
    assert (1-Q(13,5*d))*Q(21,20)>1
    factor = 1+Q(21,80*d*d)
    print("Grid",K,d,I,lower,upper,"largest knot bound",best,
          "bound between knots",ceil(best[0]*factor.numerator,factor.denominator))
    assert best[0]*factor < 143720000000
    assert outside[0]*factor < 143715000000


def primitive(i,R):
    if i==0:
        return 0,0
    lo,hi = negative_log(i,R)
    c = (4*R*i-3*i*i)*Z
    return c-2*i*i*hi, c-2*i*i*lo


def lower_rate(lam, count, target):
    R = K = 512
    N = (K*lam.numerator)//(4*lam.denominator)
    counts, costs = [0]*(K+1), [0]*(K+1)
    for j in range(R):
        val = primitive(j+1,R)[1]-primitive(j,R)[0]
        h = ceil(val*P,4*R*Z)
        assert 0 <= h <= P
        k = (h*K+P//2)//P
        counts[k] += 1
        costs[k] += h
    # The counts round the jump only for selecting an event.
    # The payoff on that event uses upper bounds for the cell means.
    size = 24
    cp,sp = packed(counts,size),packed(costs,size)
    c,u = [1]+[0]*N,[0]*(N+1)
    value = Q(0)
    for i in range(count):
        assert sum(c)<=R**i and sum(u)<=i*P*sum(c)
        value += lam**i/factorial(i)*(lam*sum(c)/4-Q(sum(u),P))/R**i
        assert (i+1)*P*R**(i+1) < 1 << (8*size)
        old = packed(c,size)
        c,u = (unpacked(old*cp,N+1,size),
               unpacked(old*sp+packed(u,size)*cp,N+1,size))
    e = sum(lam**i/factorial(i) for i in range(26))
    e += lam**26/factorial(26)/(1-lam/27)
    result = value/e
    assert result>0 and result**2 > target**2*lam
    n = OUT*OUT*result*result/lam
    print("At intensity",lam,"with",count,"selections, lower bound",
          isqrt(n.numerator//n.denominator))


if __name__=="__main__":
    print("All normalized bounds are in units of 1/10^12")
    lower_rate(Q(19,10), 6, Q(14367,100000))
    lower_rate(Q(193,100), 10, Q(143715,10**6))
    grid(512,256,32,80,1024)
    grid(64,64,132,256,3200)
