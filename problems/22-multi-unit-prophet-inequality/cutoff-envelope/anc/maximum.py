"""Concavity and enclosure near the unique maximizing intensity."""
from pathlib import Path
from runpy import run_path
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt

if not __debug__:
    raise SystemExit("enable assertions")

lib = run_path(str(Path(__file__).with_name('intensity.py')))
P, Z, OUT = (lib[k] for k in ("P","Z","OUT"))
primitive, ceil, packed, unpacked = (lib[k] for k in ("primitive","ceil","packed","unpacked"))
K = 1024
I = 20
N = 560
D = 1024
LOW, HIGH = 1843, 2151
S = 10**12


def lower_tables():
    costs = [0]*(K+1)
    counts = [0]*(K+1)
    for j in range(K):
        h = ceil((primitive(j+1,K)[1]-primitive(j,K)[0])*P,4*K*Z)
        assert 0<=h<=P
        bucket = (h*K+P//2)//P
        counts[bucket] += 1
        costs[bucket] += h
    size = 36
    cp,sp = packed(counts,size),packed(costs,size)
    c,u = [1]+[0]*N,[0]*(N+1)
    tables = []
    for i in range(I+1):
        assert sum(c)<=K**i and sum(u)<=i*P*sum(c)
        count = cost = 0
        records = []
        for a,b in zip(c,u):
            count += a
            cost += b
            records.append((count,cost))
        tables.append(records)
        if i == I:
            break
        assert (i+1)*P*K**(i+1)<1<<(8*size)
        old = packed(c,size)
        c,u = (
               unpacked(old*cp,N+1,size),
               unpacked(old*sp+packed(u,size)*cp,N+1,size))
    return tables


def endpoint(z,p,q):
    return max(z*p,z*q)


def test():
    upper = lib["tables"](lib["majorant"](K),N,I)
    lower = lower_tables()

    @lru_cache(maxsize=None)
    def values(i,z):
        # H_i(a), where a=z/(4D).
        n = z*K//(4*D)
        assert 0 <= n <= N
        a,b = upper[i][n]
        c,u = lower[i][n]
        hi = Q(z*K*a-4*D*b,4*D*K*P)
        lo = Q(z*P*c-4*D*u,4*D*P*K**i)
        assert lo <= hi
        return max(0,lo),hi

    def bound(i,z):
        L,U = Q(z,D),Q(z+1,D)
        r = i-Q(1,2)
        Hlo,Hhi = values(i,z)[0],values(i,z+1)[1]
        e,h = 4,40
        Glo = max(0,(values(i,z)[0]-values(i,z-e)[1])*(4*D)/e)
        Ghi = min(1,(values(i,z+1+e)[1]-values(i,z+1)[0])*(4*D)/e)
        assert Glo<=Ghi
        density = Q(0)
        if i:
            diff = values(i,z)[1] - 2*values(i,z-h)[0] + values(i,z-2*h)[1]
            assert diff>=0
            density = Q(z+1,z-2*h)**((i-1)//2)*diff*Q(4*D,h)**2
        c1 = 1+max(r*(r-1)/L**2,r*(r-1)/U**2)+max(-2*r/L,-2*r/U)
        c2 = (max(r/L,r/U)-1)/2
        y = endpoint(c1,Hlo,Hhi)+endpoint(c2,Glo,Ghi)+density/16
        assert isinstance(y,Q)
        return ceil(endpoint(y,L**i,U**i)*S, factorial(i))

    assert Q(LOW,D)>1 and Q(HIGH,D)<Q(211,100)
    j = I+1
    tail = 10*j*j*Q(211,100)**j/factorial(j)/(1-Q(211*(j+1),100*j*j))
    assert tail<Q(1,10**7)
    peak = max((sum(bound(i,z) for i in range(I+1))+ceil(tail*S,1), z)
               for z in range(LOW,HIGH))
    print("Upper bound on exp(lambda) sqrt(lambda) times second derivative",peak)
    assert peak[0] < 0

    def value(z):
        a = Q(z,D)
        probs = [a**i/factorial(i) for i in range(I+1)]
        t = probs[-1]*a/(I+1)/(1-a/(I+2))
        lo = sum(w*values(i,z)[0] for i,w in enumerate(probs))/(sum(probs)+t)
        hi = (sum(w*values(i,z)[1] for i,w in enumerate(probs))+t*a/4)/sum(probs)
        assert 0 < lo <= hi
        return isqrt(int(lo*lo*S*S/a)),1+isqrt(int(hi*hi*S*S/a))

    left,mid,right = 1965,1981,1999
    print("Outer and interior point bounds", [(z,value(z)) for z in [left,mid,right]])
    assert value(mid)[0]>max(value(left)[1],value(right)[1],143716500000)
    upper_knot = max(value(z)[1] for z in range(left,right+1))
    overall = ceil(upper_knot*(80*D**2+21),80*D**2)
    print("Upper bound between knots",overall)
    assert overall < 143716800000


if __name__=="__main__":
    test()
