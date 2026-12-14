"""Rational Riemann sums in the normal comparison, M >= 576."""
from math import isqrt
from fractions import Fraction as F
if not __debug__:
    raise SystemExit("run without -O")

R, Q = 2**14, 10**14
def loglower(a,b):
    # 1/2 <= a/b <= 1, lower bound on -Q log(a/b)
    w=(b-a)*Q//(b+a)
    z,ret=w,0
    for j in range(1,34,2):
        ret+=z//j
        z=z*w*w//(Q*Q)
    return 2*ret
log2=loglower(1,2)
def g(i):
    if not i:return Q,Q
    j=i;l=0
    while 2*j<R:
        j*=2
        l+=log2
    l+=loglower(j,R)
    y=Q-i*(Q+l)//R
    return max(0,y-2000),min(Q,y+Q//(3*575)+1)

def up(n,d):
    return -(-n//d)
def check():
    def atan(x):return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(10))
    assert 4*(atan(F(1,2))+atan(F(1,3)))>F(3141,1000)
    assert F(399,1000)**2>1/F(6282,1000)
    assert F(243,1000)**2*F(628,100)*F(271,100)>1
    assert (1-F(4,27*576)/F(36,10000))**3>F(25,36)
    v=Q*36//10000
    slopes=[]
    a=Q
    for i in range(R):
        b,_=g(i+1)
        c=a**3*max(abs(3*b-2*Q),abs(3*a-2*Q))
        r=Q-b
        d=a**4*(5*Q*Q+30*r*Q+18*r*r)
        first=up(243*c,6000*v*Q**2)
        second=up(399*d,1000*24*120*v*isqrt(v*Q)*Q**3)
        slopes.append(first+second)
        v+=b*b//(Q*R)
        _,a=g(i+1)
    old=total=0
    for x in reversed(slopes):
        old=max(old,x)
        total+=old
    top=F(36,10000)+F(7,54)+F(1,6*575)+F(1,(3*575)**2)
    assert top<F(3655,10000)**2
    bound=F(399,1000)*F(3655,10000)+F(total,24*R*Q)
    print('Correction rounded up to billionths',up(total*10**9,24*R*Q))
    print('Total rounded up to billionths',up(bound.numerator*10**9,bound.denominator))
    assert F(total,24*R*Q)<F(4509,1000000)
    assert bound<F(1516,10000)
if __name__=='__main__':check()
