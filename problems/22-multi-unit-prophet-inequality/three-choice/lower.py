"""Poisson controls for k = 3. Integer and rational checks."""
from fractions import Fraction as F
from pathlib import Path
from math import factorial
if not __debug__:
    raise SystemExit("assertions required")
R=Path(__file__).resolve().parent
T=400
U=10**7
D=10**60
q=list(map(int,(R/'rates.txt').read_text().split()))
rates=[tuple(q[i::T]) for i in range(T)]
assert len(q)==3*T
assert all(0<x<y<z<18*U for x,y,z in rates)
assert all(x>=y for a,b in zip(rates,rates[1:]) for x,y in zip(a,b))
Q=20
p=F(Q,T)
M=13
# e^{A t} and integral, lambda 20.
exp=sum((-p)**i/factorial(i) for i in range(14))
coef=[exp*p**l/factorial(l) for l in range(M)]
integ=[sum((-p)**i/factorial(i)/(l+i+1) for i in range(14))*p**l/(factorial(l)*T) for l in range(M)]
def step(y):
    # lower transition matrix and integral over one cell
    e=3
    P=[[F(0)]*e for _ in range(e)]
    S=[[F(i==j) for j in range(e)] for i in range(e)]
    A=[F(0)]*9;B=A.copy()
    for i,v in enumerate(y):
        P[i][i]=1-F(v,U*Q)
        if i:P[i][i-1]=F(v,U*Q)
    for l in range(M):
        for i in range(e):
            for j in range(i+1):
                A[3*i+j]+=S[i][j]*coef[l];B[3*i+j]+=S[i][j]*integ[l]
        S=[[P[i][i]*S[i][j]+P[i][i-1]*S[i-1][j] for j in range(e)] for i in range(e)]
    return [a*D//1 for a in A],[b*D//1 for b in B]
def rate_bellman(ms):
    # Find an upper bound on v'_{j-1}-v'_j.
    knots=[0]+sorted(set(q))
    V=[[0,0,0] for i in knots]
    worst=0
    for idx,((a,b,c),(u,v)) in enumerate(zip(rates,ms)):
        for row,x in zip(V,knots):
            r,s,t=min(x,a),min(x,b),min(x,c)
            y,z,w=row
            d1=r*D-a*y
            d2=s*D-b*(z-y)
            d3=t*D-c*(w-z)
            worst=max(worst,20*d1-19*d2,20*max(d1,d2)-19*d3)
            row[0]=(u[0]*y+v[0]*r*(D//U))//D
            row[1]=(u[3]*y+u[4]*z+(v[3]*r+v[4]*s)*(D//U))//D
            row[2]=(u[6]*y+u[7]*z+u[8]*w+(v[6]*r+v[7]*s+v[8]*t)*(D//U))//D
    assert worst*1000 < 691*20*D*U
    print('derivative upper before allowance in 1e-6 units',worst*10**6//(20*D*U)+1,flush=True)
def exp_low(u):
    assert 0<=u<=21 and (D*u).denominator == 1
    # lower bound for exp(-u), u<=21
    b=1<<96
    assert F(2*b,D)+F(21**2,2*b) < F(1,10**24)
    v=D-(D*u+b-1)//b
    for _ in range(96):v=v*v//D
    return v
def coverage(ms):
    a,b,c=0,0,D
    terms=[]
    for (u,v),x in zip(ms[::-1],rates[::-1]):
        for j in range(3):
            term=(a*v[j]+b*v[j+3]+c*v[j+6])//D
            terms.append((x[j],term))
        a,b,c=[(a*u[j]+b*u[j+3]+c*u[j+6])//D for j in range(3)]
    terms.sort();idx=0;A=0;B=sum(w for _,w in terms)
    assert min(q)*2000>U and B*10**9//D>=873930001
    print('live time lower e-9',B*10**9//D,flush=True)
    worst=D
    for i in range(1,42001):
        # test grid 0.0005,...,21
        x=i*(U//2000)
        while idx<len(terms) and terms[idx][0]<=x:
            y,w=terms[idx]
            A+=y*w;B-=w;idx+=1
        pay=A+x*B
        # upper Poisson benchmark times U*D
        e=exp_low(F(i,2000))
        prophet=3*U*D-(e*(6*U*U+4*x*U+x*x))//(2*U)
        if pay*10**9//prophet<worst:worst=pay*10**9//prophet;at=i
    assert idx==len(terms) and worst>=873925000 and A*10**9//(3*U*D)>=873925000
    print('coverage lower e-9',worst,at,'final lower',A*10**9//(3*U*D),flush=True)
def bellman():
    H=list(map(int,(R/'h.txt').read_text().split()))
    assert len(H)==1681 and all(0<x<=y<=2*10**9 for x,y in zip(H,H[1:]))
    # layer formula for linear interpolation table, terminal slope 0
    def epair(x):
        e=exp_low(F(x,80))
        return e,e+10**36
    def f(x,e):
        return e*(6*80**2+4*x*80+x*x)
    low=2*D*80**2*H[0]
    for i in range(1,len(H)):
        low+=80*(H[i]-H[i-1])*(f(i-1,epair(i-1)[0])-f(i,epair(i)[1]))
    assert H[0]>=320000000 and H[-1]<=1772000000
    assert low*10//(2*D*80**2) >= 11442544000
    print('H prophet e-10',low*10//(2*D*80**2),flush=True)
if __name__=='__main__':
    bellman()
    ms=list(map(step,rates))
    coverage(ms)
    rate_bellman(ms)
