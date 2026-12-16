"""Rational certificate for every degree in the two-direction argument.

Run from this folder, Python 3.10 or later with assertions enabled. The
displayed upper bounds are obtained by integer division, using a strict
lower bound for the reciprocal exponential in the denominator.
"""
from fractions import Fraction as Q
from math import factorial
from itertools import accumulate
from pathlib import Path
from functools import cache

if not __debug__:
    raise SystemExit("assertions required")

N, M = 28, 110
base = Q(2614,1000)
rho, delta, tau = Q(414,1000), Q(23,100), Q(7,100)
scale = 10**18
data = Path('two-way-weights.txt').read_text().splitlines()
assert len(data) == N+1
h,g,b,r,k = ([Q(0)] for _ in range(5))
for line in data[:-1]:
    u,v,w,y,z = map(int,line.split())
    for seq,value in zip((h,g,b,r),(u,v,w,y)):
        seq.append(Q(value,10**12))
    k.append(z)
C = Q(int(data[-1]),10**12)
for i in range(N+1,M+1):
    h.append(C/(i*(i-1)))
    g.append(h[i]/2)
    b.append((rho*i-delta)*h[i])
    r.append(Q(0))
    k.append(k[-1])
G = [Q(0), *accumulate(g[1:])]
H = [Q(0), *accumulate((i+1)*h[i]+b[i] for i in range(1,M+1))]
p = [x-y for x,y in zip(h,g)]

def gain(i,s):
    return r[i]*max(0,s-k[i])

def credit(a,c):
    return gain(c-1,a-1)+gain(c,a-1)

@cache
def lower(x):
    """Integer at most scale*exp(x), via downward-rounded Taylor/Horner."""
    assert x > 0
    y = x.numerator*scale//x.denominator
    f = scale
    for j in range(64,0,-1):
        f = scale + y*f//(j*scale)
    return f

def single(x,y):
    """L(x) <= y."""
    a, c = lower(x), lower(y)
    assert scale*(a+c) < a*c

def double(x,y,z):
    """L(x)+L(y) <= z."""
    a, d, c = lower(x), lower(y), lower(z)
    assert (a-scale)*(d-scale)*c > a*d*scale

def reciprocal(z):
    """Degree-19 Taylor lower bound for exp(-z)."""
    y = sum((-z)**j/factorial(j) for j in range(20))
    assert 0 < z and 0 < y
    return y

def check():
    assert all(h[i] >= h[i+1] > 0 for i in range(1,N+1))
    assert g[1] == g[2] == b[1] == b[2] == b[3] == 0
    assert all(g[i] >= g[i+1] for i in range(3,N+1))
    assert all(h[i] >= g[i] >= 0 and b[i] >= 0 for i in range(1,N+2))
    assert all(r[i] >= r[i+1] and k[i] <= k[i+1] for i in range(1,N+1))
    assert k[1] >= 4 and r[N+1] == 0
    assert all(p[i] >= r[i]+g[N+1]/2 for i in range(1,N+1))
    assert G[N] >= 2*b[N+1]+C/(2*N) and rho*N > 2*delta
    assert g[N] >= h[2*N+1]
    assert 2 > (1+rho)**2 and (1+rho)*(1+2*delta) > 2
    assert 2*N*(N-1) >= ((1+rho)*N-Q(1,2)-delta)**2
    linear = 0
    for i in range(1,N+1):
        for s in range(max(i+1,4),2*N+3):
            q = max(G[s-2], G[s//2-1]+G[(s+1)//2-1])
            assert p[i]*(s-max(i+1,4))+G[i-1] >= b[i]+gain(i,s)+q/2, (i,s)
            linear += 1
    for i in range(N+1,2*N+1):
        for j in range(3,N+1):
            assert (2*j-i-1)*p[i]+G[i-1]-G[j-1] >= b[i], (i,j)
            linear += 1
    print('support comparisons',linear)

    assert lower(2*h[1]) > 2*scale and 10*h[3] <= 1
    for i in range(2,N+2):
        single(2*h[i],H[i]+h[2])
    single(2*h[1]+h[2],3*h[1]-h[2])
    assert (1+rho)*C >= 2+tau
    assert (1-delta)*C*N >= 2+tau*(N+2) and (1-delta)*C > tau

    guard = Q(1759,10000)
    assert lower(Q(693148,10**6)) > 2*scale
    assert (reciprocal(guard)*Q(200,193))**200 * Q(386,7)**7 > 1
    double(2*h[N+1],2*h[N+1],2*H[N+1]+h[1]+h[2]+guard-Q(693148,10**6))
    count = 0
    for a in range(3,M+1):
        t = h[a-1]+Q(7,4)*h[a] if a < M else 0
        for c in range(2,min(a-1,N)+1):
            double(2*h[a],t+h[c],H[a]+H[c]+h[1]+h[2]+credit(a,c))
            count += 1
    print('paired logarithmic comparisons',count)
    x = 2*h[9]
    y = h[8]+Q(7,4)*h[9]+h[2]
    z = H[9]+H[2]+h[1]+h[2]+Q(18,100)
    assert credit(9,2) == Q(183898167272,10**12)
    assert reciprocal(z/2)**2 > (1-reciprocal(x))*(1-reciprocal(y))

    total = sum(h[:N+1])+C/N
    assert reciprocal(total) > 1/base
    print('total weight',total,'exponential below',base)
    for n in (4,8,16,32,64):
        upper = 1/reciprocal(sum(h[1:n]))**n
        print(n, 'couples, at most', (upper.numerator-1)//upper.denominator)

if __name__ == "__main__":
    check()
