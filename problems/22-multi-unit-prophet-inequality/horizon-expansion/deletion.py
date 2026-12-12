"""Upper bound on the joint guarantee of a flow and its uniform deletion."""
from math import comb
from pathlib import Path
if not __debug__:
    raise SystemExit("assertions required")
n,k,m=100,3,97
U=2**61
D=2**135
p,Q=46454,10**6
cut=(11,31,52) # greatest active short rejection count by slots remaining
a,t,d=[list(map(int,row.split())) for row in Path(__file__).with_name("uniform100.txt").read_text().splitlines()]
assert all(len(v)==k*m for v in [a,t,d])
assert 0<min(a) and max(a)<U and 0<min(t) and max(t)<U
assert t==sorted(t) and d==sorted(d,reverse=True) and d[-1]>0
def prophet(n,x,u):
    return k*u**n-sum((k-j)*comb(n,j)*x**j*(u-x)**(n-j) for j in range(k))

# Lower comparison. Exact occupancy at common denominator U**n.
W=U**n
w=[0]*(k*m)
y=[0]*(k*m)
z=[0,0,W]
for b in range(m-1,-1,-1):
    for j in range(k-1,-1,-1):
        i=m*j+b
        w[i]=z[j]
        y[i],rem=divmod(w[i]*a[i],U)
        assert not rem
        if j:z[j-1]+=y[i]
        z[j]-=y[i]
forced=sum((j+1)*v for j,v in enumerate(z))
assert forced+sum(y)==k*W
slope=sum(w)+forced
base=0
order=sorted(range(k*m),key=lambda i:a[i])
lower=U*slope//(n*W)
counts=[prophet(n,x,U) for x in t]
for l,i in enumerate(order):
    slope-=w[i]
    base+=U*y[i]
    x=t[l]
    derivative=n*sum(comb(n-1,j)*x**j*(U-x)**(n-1-j) for j in range(k))
    for v in [a[i],a[order[l+1]] if l+1<k*m else U]:
        h=counts[l]+(v-x)*derivative
        if h>0:lower=min(lower,(base+v*slope)//h)
print('100-draw guarantee times 2^61 at least',lower)
# Dual test. The escape is the uniform live-time upper bound.
# The ratio on the short projection is constrained by the one cut below.
esc=7378697629483822*(D//U)
extra=D//1000
lengths=[x-y for x,y in zip(d,d[1:]+[0])]
calls=[0]*(k*m)
v=esc*U
for l in range(k*m):
    calls[order[l]]=v
    v+=lengths[l]*t[l]
# All path weights in units 1/(D U m Q).
val=[j*(v*m*Q+extra*p*m*U) for j in range(k+1)]
for b in range(1,m+1):
    for j in range(1,k+1):
        idx=(j-1)*m+b-1
        here=(b<=cut[j-1])
        nextcell=(b-1<=cut[j-1])
        r=p*((m-b)*here+(b-1)*nextcell)
        s=(m-b)*(p if here else Q)+b*(p if nextcell else Q)
        no=val[j]+extra*r*U
        yes=val[j-1]+extra*s*U+d[order.index(idx)]*U*m*Q
        val[j]=calls[idx]*m*Q+max(no,yes)
den=(n*esc*W+sum(b*h for b,h in zip(lengths,counts)))*Q**(n-1)+extra*W*prophet(n-1,p,Q)
num=val[-1]*W*Q**(n-1)
den*=m*Q
upper=-(-num//den)
print('joint upper times 2^61 at most',upper)
print('gap numerator',lower-upper)
assert (lower-upper)*10**9>=U
