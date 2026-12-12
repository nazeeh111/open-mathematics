"""Check the first row directly with Exp(1) formulas and no knot search."""
from fractions import Fraction as F
from pathlib import Path
from math import factorial, isqrt
k,T,m,*xy=map(int, Path("actions.txt").read_text().splitlines()[0].split())
kk,t,p0,v0,A,c0=map(int,Path("recheck.txt").read_text().splitlines()[0].split())
assert kk==k==1 and t==T
E=10**9
G,U=64,2**42
points=list(zip(xy[::2],xy[1::2]))
assert len(points)==m
v=0
for i in range(T):
    v=max(((T*G-q)*v+G*h+T*G-1)//(T*G) for q,h in points)
assert v==v0
slopes=[F(G*(h-H),q-Q) for (Q,H),(q,h) in zip(points,points[1:])]+[F(0)]
assert all(a>=b for a,b in zip(slopes,slopes[1:]))
# e^x > a positive finite Taylor sum. This bounds 1-e^-x from below.
p=points[0][1]
for (q,h),s,t in zip(points[1:],slopes,slopes[1:]):
    lower=1-1/sum(F(q,G)**i/factorial(i) for i in range(81))
    p+=int((s-t)*lower)
assert p>=p0>v0
n=40
log4_upper=4*sum(F(1,(2*j+1)*3**(2*j+1)) for j in range(n))+4*F(1,(2*n+1)*3**(2*n+1))*F(9,8)
area_upper=(log4_upper+F(11,6))/12
assert area_upper<F(A,12*G*E)
c=(p0-v0)*E//p0
assert c==c0 and c<E//2
gap=c-100000-1-isqrt(A*c*(E-c)//(12*G*E))
assert gap>0
print("p0, independent p, v0, c0, strict extra in nanounits",p0,p,v,c,gap)
print("A from verifier in units 1/(12*64*10^9)", A)
print("A1 analytical bound rounded up to the same units", -(-area_upper*12*G*E//1))
