"""Separate decimal calculations for diagnostic purposes."""
from decimal import Decimal as D, getcontext
from pathlib import Path
from collections import defaultdict

if not __debug__:
    raise SystemExit("enable assertions")
getcontext().prec = 44
rates = list(map(int,Path('../rates.txt').read_text().split()))
H = list(map(int, Path('../h.txt').read_text().split()))
assert len(rates)==1200 and len(H)==1681
r = [[D(a) / 10**7 for a in rates[j*400:(j+1)*400]] for j in range(3)]
assert all(x > y for a in r for x,y in zip(a,a[1:]))
assert all(0 < x < y < z < 18 for x,y,z in zip(*r))
assert H[0] >= 320000000 and H[-1] <= 1772000000 and all(x<=y for x,y in zip(H,H[1:]))
print("distinct rates",len(set(rates)), r[0][-1],r[2][0],"H ends",H[0],H[-1],flush=True)

def gamma(x):
    y = (-x).exp()
    return (3 - (3+2*x+x*x/2)*y, (1+x+x*x/2)*y)

# Integrate the affine function against the gamma density using
# integrals of x^2 exp(-x) / 2 and x^3 exp(-x) / 2.
def survival_moments(x):
    y = (-x).exp()
    a = y * (1+x+x*x/2)
    return a, 3*a + x*x*x*y/2
m,n = survival_moments(D(0))
total = D(0)
for i,(a,b) in enumerate(zip(H,H[1:])):
    u,v = survival_moments(D(i+1)/80)
    total += (a-i*(b-a))*(m-u) + 80*(b-a)*(n-v)
    m,n = u,v
expectation = (total + H[-1]*m)/10**9
print('raw reward expectation',expectation,flush=True)
assert expectation>D('1.1442544')

# For A with rates a<b<c, use closed-form divided differences of
# exp(-x/400) and (1-exp(-x/400))/x. Pack the lower triangle by rows.
def operators(a,b,c):
    def matrix(x,y,z):
        L = (x-y)/(b-a)
        M = (y-z)/(c-b)
        return x, b*L, y, c*b*(L-M)/(c-a), c*M, z
    e = [(-t/400).exp() for t in (a,b,c)]
    return matrix(*e), matrix(*[(1-u)/t for u,t in zip(e,(a,b,c))])
steps = [(ls,*operators(*ls)) for ls in zip(*r)]
def product(row, op):
    a,b,c=row
    x,y,z,u,v,w=op
    return a*x+b*y+c*u, b*z+c*v, c*w
row = (D(0),D(0),D(1))
weights = {}
for ls, S, J in reversed(steps):
    for x,w in zip(ls,product(row,J)):
        assert w > 0
        weights[x] = weights.get(x,0)+w
    row = product(row,S)

# On each segment L=a+bx, the derivative of L'B-LB' is -LB'' >=0.
# Check the endpoints and any interior minimum via bisection.
def minimum(weights, benchmark):
    a,b = D(0),sum(weights.values())
    left = D(0)
    best=(b,left)
    for right,w in sorted(weights.items()):
        def test(x):
            v,d=benchmark(x)
            return b*v-(a+b*x)*d
        if test(left)<0 and test(right)>0:
            lo,hi=left,right
            for _ in range(68):
                x = (lo+hi)/2
                if test(x)<0:
                    lo=x
                else:
                    hi=x
            best = min(best, ((a+b*x)/benchmark(x)[0],x))
        best=min(best, ((a+b*right)/benchmark(right)[0],right))
        a += w*right
        b -= w
        left = right
    return min(best,(a/3,D('Infinity'))),a/3
print("initial slope",sum(weights.values()),flush=True)
cm,tail = minimum(weights,gamma)
print("continuous min and tail", cm,tail,flush=True)
assert cm[0] > D('0.873925')
worst = (D(-1),None)
for x in [D(0)]+sorted(weights):
    y=z=w=D(0)
    for i,((a,b,c),(s,t,u,v,l,g),(d,e,f,h,k,m)) in enumerate(steps):
        p,q,r3 = min(x,a),min(x,b),min(x,c)
        d1,d2,d3=p-a*y,q-b*(z-y),r3-c*(w-z)
        val = max(d1-19*d2/20,max(d1,d2)-19*d3/20)
        if val > worst[0]:
            worst=(val,(i,x,d1,d2,d3))
        y,z,w=s*y+d*p, t*y+u*z+e*p+f*q, v*y+l*z+g*w+h*p+k*q+m*r3
print("derivative proxy and interval",worst,flush=True)
assert worst[0] < D('.691')

# A second check uses the finite state probabilities directly.
def discrete(N):
    def benchmark(x):
        p=x/N
        y=1-p
        z=y**(N-3)
        return 3-y*z*(3*y*y+2*x*y+(N-1)*x*p/2), z*(y*y+(N-1)*p*y+(N-1)*(N-2)*p*p/2)
    row = [D(0),D(0),D(1)]
    weights = defaultdict(D)
    for i in reversed(range(N)):
        k=i*400//N
        l=min(400,N*(k+1)-400*i)
        new=[D(0)]*3
        for j,mass in enumerate(row):
            level = r[j][k] if l==400 else (l*r[j][k]+(400-l)*r[j][k+1])/400
            weights[level] += mass/N
            delta=mass*level/N
            new[j]+=mass-delta
            if j:
                new[j-1]+=delta
        row = new
    answer=minimum(weights,benchmark)
    print("finite",N,answer, flush=True)
    assert answer[0][0]>=D('.87392')-D('1.9')/N
for N in (9000,9001,9200):
    discrete(N)
