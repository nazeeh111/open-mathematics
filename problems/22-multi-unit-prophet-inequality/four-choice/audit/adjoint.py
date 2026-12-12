"""Enclose both final rewards by an adjoint calculation with positive uniformization."""
from pathlib import Path
from math import factorial
from fractions import Fraction as F

R=10**45
U=10**7
D=22*U
rows=range(4)
T=360
assert D//22==U
weights=list(map(int,Path('../rates.txt').read_text().split()))
assert len(weights)==1440 and min(weights)>U//2000 and max(weights)<D
rates=[weights[i::T] for i in range(T)]
assert all(all(p[j]>p[j-1] for j in (1,2,3)) for p in rates)
assert all(all(a>=b for a,b in zip(p,q)) for p,q in zip(rates,rates[1:]))

def ceil(n,d): return -((-n)//d)
def scale(x): return (x.numerator*R//x.denominator,ceil(x.numerator*R,x.denominator))
z=F(22,T)
def alt(n):return sum((-z)**i/factorial(i) for i in range(n+1))
low,high=alt(19),alt(20)
assert 0<low<high<1
M=18
# Coefficients of B^k, B=I+A/22, in exp(A/360) and its time integral.
scalar=[]
partial=0
for k in range(M+1):
    c=z**k/factorial(k)
    partial+=c
    sm=(scale(low*c)[0],scale(high*c)[1])
    jm=(scale(max(F(0),1-high*partial)/22)[0],scale((1-low*partial)/22)[1])
    assert 0<=sm[0]<=sm[1] and 0<=jm[0]<=jm[1]
    scalar.append((sm,jm))
tail=2*z**(M+1)/factorial(M+1)
assert z/(M+2)<F(1,2)
extras=(scale(tail)[1],scale(tail/T)[1])
def matrices(p):
    powers=[[int(i==j) for j in rows] for i in rows]
    den=1
    ms=[[[[0,extra] for j in rows] for i in rows] for extra in extras]
    for pair in scalar:
        for i in rows:
            for j in range(i+1):
                val=powers[i][j]
                assert 0<=val<=den
                for matrix,(l,h) in zip(ms,pair):
                    a=matrix[i][j]
                    a[0]+=val*l//den
                    a[1]+=ceil(val*h,den)
        powers=[[(D-p[i])*powers[i][j]+(p[i]*powers[i-1][j] if i else 0)
                 for j in rows] for i in rows]
        den*=D
    return ms
def row_product(v,m):
    out=[]
    for j in rows:
        lo=hi=0
        for i in rows:
            q=[x*y for x in v[i] for y in m[i][j]]
            lo+=min(q)
            hi+=max(q)
        out.append((lo//R,ceil(hi,R)))
    return out
def row_A(v,p):
    out=[]
    for i in rows:
        hi=-v[i][0]*p[i]
        lo=-v[i][1]*p[i]
        if i<3:
            lo+=v[i+1][0]*p[i+1]
            hi+=v[i+1][1]*p[i+1]
        out.append((lo//U,ceil(hi,U)))
    return out
def minus_half_step(v,w):
    return [(a-ceil(d,720),b-c//720) for (a,b),(c,d) in zip(v,w)]
r=[(0,0)]*3+[(R,R)]
s=[(0,0)]*4
terms=[]
for p in reversed(rates):
    S,J=matrices(p)
    rS=row_product(r,S)
    rSA=row_A(rS,p)
    coeff_v=row_product(r,J)
    coeff_w=minus_half_step(row_product(s,J),rSA)
    terms.extend(zip(p,coeff_v,coeff_w))
    s=minus_half_step(row_product(s,S),row_A(rSA,p))
    r=rS
terms.sort()
assert all(a<=b and c<=d for p,(a,b),(c,d) in terms)
print('combined reward widths at saturation in units of 10^-45 (ceil)',*[ceil(sum(t[0]*(t[j][1]-t[j][0]) for t in terms),U) for j in [1,2]],flush=True)
# Enclose exp(-x) by alternating sums of degrees 13 and 14 at x/512, then square.
coeff=[(-1)**k*(512*U)**(14-k)*(factorial(14)//factorial(k)) for k in range(15)]
def exp_pair(x):
    full=0
    for t in coeff[::-1]: full=full*x+t
    a=R*(full-x**14)//coeff[0]
    b=ceil(R*full,coeff[0])
    assert 0<a<=b<=R
    for _ in range(9):
        a=a*a//R
        b=ceil(b*b,R)
    return a,b
mesh=sorted(set(weights)|set(range(U//2000,D+1,U//2000)))
i=zero_v=zero_w=0
dv=sum(t[1][0] for t in terms)
dw=sum(t[2][0] for t in terms)
best_v=(10**12,0)
best_w=best_v
for x in mesh:
    while i<len(terms) and terms[i][0]<=x:
        l,(a,b),(c,d)=terms[i]
        zero_v+=l*a
        zero_w+=l*c
        dv-=a
        dw-=c
        i+=1
    v,w=zero_v+x*dv,zero_w+x*dw
    u,h=exp_pair(x)
    B=4*R-u*(24*U**3+18*U**2*x+6*U*x*x+x**3)//(6*U**3)
    Y=ceil(h*x**5,12*U**5)
    assert B>0
    best_v=min(best_v,(v*10**9//(U*B),x))
    best_w=min(best_w,((w*10**9-894540000*U*Y)//(U*B),x))
assert len(mesh)==45440 and i==1440 and dv==dw==0
assert v*10**6 >= 4*894545*R*U and w>R*U
assert best_v[0]>=894545000 and best_w[0]>=188000000
print('points',len(mesh),'v and correction ratios in billionths with x in ten-millionths',best_v,best_w)
print('saturation lower in billionths',v*10**9//(U*R),w*10**9//(U*R))
