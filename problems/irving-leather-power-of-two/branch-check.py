"""Rational certificate for every degree in the branching argument.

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

N = 38
M = 4*N
eps, lam = Q(94,1000), Q(129,1000)
base = Q(2575,1000)
rho, delta, tau = Q(414,1000), Q(23,100), Q(7,100)
scale = 10**18
data = Path('branch-weights.txt').read_text().splitlines()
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

def graph():
    """Bounds valid uniformly on the initial parameter intervals."""
    a, b = Q(34657,100000), Q(1463,10000)
    D = Q(1,5)
    assert a-b >= D
    assert reciprocal(2*b) > Q(744,1000)
    assert reciprocal(Q(34658,100000)+b) > Q(60,100)
    assert 3*Q(744,1000)**2*reciprocal(D) > 1
    for r,c in [(Q(744,1000), Q(982,1000)),(Q(60,100), Q(75,100))]:
        assert r**2*(1+r) > c**2
    for c,d,t in [(600,D,70),(600,2*D,130),(750,D,80),(982,D,94)]:
        assert (1000+c)*reciprocal(Q(t,1000)) > 1000+c*Q(scale,lower(d))
    single(a,4*a-Q(13,100))
    single(2*a+Q(1462,10000),3*a-b-eps)
    assert b > 3*Q(6,100)*(1/reciprocal(7*b/3)-1)
    assert (1-Q(scale,lower(a+b)))**2*reciprocal(Q(16,100)) > (
        (1-reciprocal(2*a))*(1-reciprocal(2*b)))
    print("local branching inequalities passed")

def check():
    assert all(h[i] >= h[i+1] > 0 for i in range(1,N+1))
    assert g[1] == g[2] == b[1] == b[2] == b[3] == 0
    assert all(g[i] >= g[i+1] for i in range(3,N+1))
    assert all(h[i] >= g[i] >= 0 and b[i] >= 0 for i in range(1,N+2))
    assert all(r[i] >= r[i+1] and k[i] <= k[i+1] for i in range(1,N+1))
    assert k[1] >= 4 and r[N+1] == 0
    assert all(p[i] >= r[i]+g[N+1]/2 for i in range(1,N+1))
    assert all(p[i] >= r[i]+g[N+1] for i in (2,3))
    assert G[N] >= 2*b[N+1]+C/(2*N) and rho*N > 2*delta
    assert g[N] >= h[2*N+1]
    assert 2 > (1+rho)**2 and (1+rho)*(1+2*delta) > 2
    assert 2*N*(N-1) >= ((1+rho)*N-Q(1,2)-delta)**2
    linear = 0
    for i in range(1,N+1):
        for s in range(max(i+1,4),2*N+3):
            q = max(G[s-2], G[s//2-1]+G[(s+1)//2-1])
            U = p[i]*(s-max(i+1,4))+G[i-1]-b[i]-gain(i,s)
            assert U >= q/2+(lam if i==1 and s>=5 else 0), (i,s)
            if i in (2,3) and s>=5:
                alpha = lam if i==2 else lam-eps
                assert U >= alpha+max(0,G[s-3]-G[s-2]/2), (i,s)
            linear += 1
    for i in range(N+1,2*N+1):
        for j in range(3,N+1):
            assert (2*j-i-1)*p[i]+G[i-1]-G[j-1] >= b[i], (i,j)
            linear += 1
    print('support comparisons',linear)

    assert Q(34657,100000) <= h[1] <= Q(34658,100000)
    assert Q(1462,10000) <= h[2] <= Q(1463,10000)
    assert eps <= lam <= Q(13,100)
    assert lower(2*h[1]) > 2*scale and 10*h[3] <= 1
    for i in range(2,N+2):
        single(2*h[i],H[i]+h[2]+(eps if i==2 else lam))
    single(2*h[N+1],H[N+1]+h[2]-lam)
    graph()
    count = 0
    for t in range(2,N+1):
        for d in range(t+1,M+1):
            z = 2*h[d] if d < M else 0
            single(h[t]+z,H[t]+2*h[1]+h[2]+gain(t,d-1)-lam)
            count += 1
    print('singleton logarithmic comparisons',count)
    assert (1+rho)*C >= 2+tau
    assert (1-delta)*C*N >= 2+tau*(N+2) and (1-delta)*C > tau

    guard = Q(1759,10000)
    assert lower(Q(693148,10**6)) > 2*scale
    assert (reciprocal(guard)*Q(200,193))**200 * Q(386,7)**7 > 1
    double(2*h[N+1],2*h[N+1],2*H[N+1]+h[1]+h[2]+guard-Q(693148,10**6))
    count = 0
    for a in range(3,M+1):
        t = h[a-1]+Q(9,5)*h[a] if a < M else 0
        for c in range(2,min(a-1,N)+1):
            double(2*h[a],t+h[c],H[a]+H[c]+h[1]+h[2]+credit(a,c))
            count += 1
    print('paired logarithmic comparisons',count)
    total = sum(h[:N+1])+C/N
    assert reciprocal(total) > 1/base
    print('total weight',total,'exponential below',base)
    for n in (4,8,16,32,64):
        upper = 1/reciprocal(sum(h[1:n]))**n
        print(n, 'couples, at most', (upper.numerator-1)//upper.denominator)

def sixteen():
    """Independent set of weights for histories on at most 16 couples."""
    rows = [[Q(int(a),10**12) for a in line.split()]
            for line in Path('branch-sixteen.txt').read_text().splitlines()]
    assert len(rows)==15 and all(len(row)==15 for row in rows)
    assert all(min(row)>=0 for row in rows)
    h,g,b = ([Q(0)]+[a[j] for a in rows] for j in range(3))
    lam = Q(13,100)
    assert Q(34657,100000) <= h[1] <= Q(34658,100000)
    assert Q(1462,10000) <= h[2] <= Q(1463,10000)
    assert lower(2*h[1]) > 2*scale and 10*h[3] <= 1
    assert g[1] == g[2] == b[1] == b[2] == b[3] == 0
    assert all(h[i] >= h[i+1] > 0 for i in range(1,15))
    assert all(g[i] >= g[i+1] for i in range(3,15))
    assert all(h[i] >= g[i] for i in range(1,16))
    assert all(rows[i-1][j] >= rows[i][j] for i in range(1,15)
               for j in range(3,15))
    def R(i,s):
        return sum(rows[i-1][3:max(3,s-1)])

    H = [0,*accumulate((i+1)*h[i]+b[i] for i in range(1,16))]
    G = [0,*accumulate(g[1:])]
    nl = ns = nf = 0
    for i in range(1,16):
        for s in range(max(4,i+1),17):
            z = (s-max(i+1,4))*(h[i]-g[i])+G[i-1]-b[i]-R(i,s)
            q = max(G[s-2], G[s//2-1]+G[(s+1)//2-1])
            assert 2*z >= q+(2*lam if i==1 and s>=5 else 0), (i,s)
            if i in (2,3) and s>=5:
                extra = lam if i==2 else lam-eps
                assert 2*z >= 2*extra+max(0,2*G[s-3]-G[s-2]), (i,s)
            nl += 1
    for t in range(2,16):
        single(2*h[t],H[t]+h[2]+(eps if t==2 else lam))
        for d in range(2,16):
            single(h[t]+2*h[d],H[t]+2*h[1]+h[2]+R(t,d-1)-lam)
            ns += 1
        for c in range(2,t):
            x = h[t-1]+Q(9,5)*h[t]+h[c]
            double(2*h[t],x,H[t]+H[c]+h[1]+h[2]+R(c-1,t-1)+R(c,t-1))
            nf += 1
    print('finite support, singleton and parent tests',nl,ns,nf)
    upper = 1/reciprocal(sum(h))**16
    assert upper < 775492
    print('finite total',sum(h),'at 16 at most',(upper.numerator-1)//upper.denominator)

if __name__ == "__main__":
    check()
    sixteen()
