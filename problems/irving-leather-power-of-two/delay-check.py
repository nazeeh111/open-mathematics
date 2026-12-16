"""Exact arithmetic for the infinite sequence in the support-delay proof.
Run from this folder with python3.10 or later and assertions enabled.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import factorial
from itertools import accumulate

if not __debug__:
    raise SystemExit("assertions required")

N, M = 24, 112
base = Q(2648,1000)
scale = 10**18
data = Path("delay-weights.txt").read_text().splitlines()
assert len(data) == N+1
h, g, b = ([Q(0)] for _ in range(3))
for line in data[:-1]:
    u,v,w = (Q(int(s),10**12) for s in line.split())
    h.append(u)
    g.append(v)
    b.append(w)
C = Q(int(data[-1]),10**12)
rho = Q(414,1000)
for i in range(N+1,M+1):
    h.append(C/(i*(i-1)))
    g.append(h[i]/2)
    b.append((rho*i-1)*h[i])
G = [Q(0), *accumulate(g[1:])]
H = [Q(0), *accumulate((i+1)*h[i]+b[i] for i in range(1,M+1))]
p = [x-y for x,y in zip(h,g)]
A = [t+h[1]+h[2] for t in H]
A[1] = 4*h[1]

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

def check():
    assert h[1] > 0 and all(h[i] >= h[i+1] > 0 for i in range(1,N+1))
    assert g[1] == g[2] == b[1] == b[2] == b[3] == 0
    assert all(0 <= g[i] <= h[i] and b[i] >= 0 for i in range(1,N+2))
    assert rho > 0 and (1+rho)**2 < 2
    assert b[N+2] <= b[N+1] and rho*N > 2
    assert G[N] >= 2*b[N+1]
    assert all(b[i] <= (i-3)*h[2] for i in range(3,N+2))
    assert all(2*p[i] >= max(g[N], g[N+1]) for i in range(3,N+1))
    assert min(g[3:N+1]) >= h[2*N+1]
    for i in range(3,2*N+1):
        for j in range(3,N+2):
            assert (2*j-i-1)*p[i]+G[i-1]-G[j-1] >= b[i], (i,j)
    for i in range(3,N+2):
        for j in range(3,N+2):
            assert G[i-1]+max(0,j-i)*p[i]+max(0,i-j)*p[j] >= b[i]+b[j], (i,j)
    print("linear checks", (2*N-2)*(N-1), (N-1)**2)
    assert lower(2*h[1]) > 2*scale
    assert C*(1+rho) > Q(2*(N+1)**2,(N+1)**2-1)
    for i in range(2,N+2):
        single(2*h[i],H[i]+h[2])
    double(2*h[2],h[1]+h[2],H[2]+A[2]-h[1])
    double(2*h[N+1],2*h[N+1],2*H[N+1]+h[1]+h[2]-Q(693148,10**6))
    assert lower(Q(693148,10**6)) > 2*scale
    single(2*h[M], H[M]-h[1])
    tests = 0
    for i in range(2,M):
        t = h[1]+h[2] if i == 2 else h[i-1]+2*h[i]
        for j in range(1,min(i-1,N)+1):
            double(2*h[i], t+h[j], H[i]+A[j]-(h[1] if i == 2 else 0))
            tests += 1
    print("paired logarithmic checks", tests)
    total = sum(h[:N+1])+C/N
    assert sum((-total)**j/factorial(j) for j in range(20)) > 1/base
    print("total weight",total,"exponential below",base)

if __name__ == "__main__":
    check()
