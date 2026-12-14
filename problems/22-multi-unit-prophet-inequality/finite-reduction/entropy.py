"""Fixed rejection budget. Tilt the limiting Poisson count."""
from fractions import Fraction as F
from math import factorial, isqrt
import sys
if not __debug__:
    raise SystemExit("enable assertions")

Q, J, B = 2**48, 1800, F(12,5)
def exp_series(x,n):
    return sum(x**i/factorial(i) for i in range(n+1))

def tilt(M):
    den=isqrt(M*Q**2)+1
    z=exp_series(-B*Q/den,24)
    q=-(-z.numerator*Q//z.denominator)
    assert 0<q<Q
    w=[0]*(J+1)
    w[M]=Q
    for j in range(M,0,-1):w[j-1]=w[j]*j//M
    for j in range(M,J):w[j+1]=w[j]*M//(j+1)
    power=[Q]
    for j in range(J):power.append((power[-1]*q+Q-1)//Q)
    return F(sum((a+J)*power[abs(j-M)] for j,a in enumerate(w)),Q*sum(w))+F(power[J-M],Q)

def check(path):
    n=2
    vals=[]
    for row in open(path):
        l,h,z=map(int,row.split())
        assert n==l<=h<=575 and z>=0
        for M in range(l,h+1):
            price=F(z*Q,2**26*isqrt(M*Q**2))+F(1,10000)
            target=exp_series(-F(1,2)-2*B*price,25)
            gap=target-F(129,128)*tilt(M)
            vals.append((gap,M,float(price)))
            assert gap>0,(M,float(gap),float(price))
        n=h+1
    assert n==576
    gap,M,v=min(vals)
    print("All 574 weighted Poisson count tests pass, least surplus at",M,"exceeds",int(gap*10**9),"billionths.")
if __name__=="__main__":check(sys.argv[1])
