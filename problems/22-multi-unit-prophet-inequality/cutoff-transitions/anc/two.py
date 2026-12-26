"""Lower comparisons for two choices. Fixed policies and the pivotal event."""
from fractions import Fraction
from math import comb, factorial
from pathlib import Path
from runpy import run_path
import sys

Q = 10**12
P = 4*10**6


def need(t, msg):
    if not t:
        raise ArithmeticError(msg)


def lower(m, y, p):
    # y is an integer in units of 1/Q. The two outputs are rounded down.
    if y < Q*(P-p)//P:
        return 0,0
    if not p:
        return 0,y-Q
    l,r = 0,Q
    target = P*y*Q**(m-1)
    while r-l>1:
        t=(l+r)//2
        if p*m*Q*t**(m-1)+(P-p)*(Q**m+(m-1)*t**m) <= target:
            l=t
        else:
            r=t
    return m*l**(m-1)//Q**(m-2),(m-1)*l**m//Q**(m-1)


def policy(m,p):
    # With j slots the first active rejection count is b[j-1].
    # The multiplier a[j-1]/4 is applied at equality.
    if 32<=m<=38:
        b,a={
            32:((6,9),(3,1)), 33:((7,9),(1,1)), 34:((7,9),(2,2)),
            35:((7,9),(2,3)), 36:((7,10),(2,1)), 37:((7,10),(3,1)),
            38:((7,10),(3,2)),
        }[m]
    else:
        L=(24*m+50)//100
        b,a=(7 if m<=40 else L,L),(4,4)
    need(0<b[0]<=b[1]<=m and 0<p<P and p%4==0,"policy")
    def solve(j,r,y):
        if not j: return 0
        if not r: return y
        q=0 if r>b[j-1] else p if r<b[j-1] else a[j-1]*(p//4)
        w,z=lower(m,y,q)
        if not q: return solve(j,r-1,z)
        return (q*solve(j-1,r,w)+(P-q)*solve(j,r-1,z))//P
    return solve(2,b[1],b[1]*Q)


def tangents():
    # exp(-i/10) <= 1/(sum_{k=0}^32 (i/10)^k/k!).
    for i in range(81):
        t=Fraction(i,10)
        b=sum(t**j/factorial(j) for j in range(33))
        yield -(-Q//b)


def pivot(m,L,s,p,den,exp):
    # Sum minorants of psi((L-(1-alpha)*r)/m).
    a=0
    for r in range(L):
        x=den*L-(den-p)*r
        a+=max(10*m*den*(Q-z)-i*x*Q for i,z in enumerate(exp))
    return p*comb(L+s,s)*p**s*(den-p)**L*a//(den**(L+s+1)*10*m*den)


def checks(file):
    data={int(t.split()[0]):list(map(int,t.split()[1:]))
          for t in Path(file).read_text().splitlines()}
    need(sorted(data)==list(range(2,87))+[100,133,180,253],"coverage")
    need(data[253][0]>=838200000000,"anchor")
    # 0.8382 - 2 sqrt(2)/254 > 0.827.
    need((8382-8270)**2*254**2>8*10**8,"telescoping")
    cuts=tuple(tangents())
    for m in range(32,512):
        v=next((data[i][0] for i in sorted(data) if i>=m),827000000000)
        # Largest strict multiple of 10^-6 on the lower side.
        l,h=0,P//4
        while h-l>1:
            t=(l+h)//2
            p=4*t
            if m*v*(P-p)**(m+1)*(P+(m+1)*p)>2*(Q-v)*P**(m+2):
                l=t
            else:
                h=t
        p=4*l
        need(0<p<P,"cutoff")
        z=policy(m,p) if m<=100 else pivot(m,(m+2)//5,1,p,P,cuts)
        c=2*(Q-v)
        if m<=36:
            need(z>c or (400*(c-z))**2*(m+2)<2*m*Q**2,"margin")
        else:
            need(z>c,("positive",m,z,c))
        print(m,v,p,z,c,z-c)


if __name__ == "__main__":
    if len(sys.argv)!=2:
        raise SystemExit("Usage: python3 -I -B two.py prices")
    checks(sys.argv[1])
