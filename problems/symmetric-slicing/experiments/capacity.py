"""Rational checks for the finite-power comparison, using no CAS or libraries.

Checks elementary inequalities in the analytic proof. Reports enclosures
for the high-power limit minus the finite-power advantage in nats, using
the scalar optimal output and a rigorous bound on its periodic correction.
"""
from fractions import Fraction as F


def atan_inverse(n):
    x=F(1,n)
    # Alternating series, last retained term negative.
    a=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(18))
    return a,a+x**37/37


def pi_bounds():
    a,b=atan_inverse(5)
    c,d=atan_inverse(239)
    assert F(314159265,10**8)<16*a-4*d<16*b-4*c<F(314159266,10**8)
    return F(314159265,10**8),F(314159266,10**8)


def exp_bounds(x):
    # Reduce x to [0,1], through degree 32 and sum a geometric remainder.
    assert x>=0
    n=1
    while x>1:
        n*=2
        x/=2
    a=t=F(1)
    for j in range(1,33):
        t*=x/j
        a+=t
    b=a+(t*x/33)/(1-x/34)
    return a**n,b**n


def decay(x):
    # Rounds the positive exponent argument outwards to keep integers small.
    D=10**36
    u=x*D
    k=u.numerator//u.denominator
    a=exp_bounds(F(k,D))[0]
    b=exp_bounds(F(k+1,D))[1]
    return F((D/b).__floor__(),D),F((D/a).__ceil__(),D)


def elementary():
    pi,PI=pi_bounds()
    assert pi**2/6>F(164,100)
    assert exp_bounds(F(9,10))[0]**2>6
    # sqrt(6) log(sqrt(6))/(sqrt(6)-1) < 8/5.
    assert F(24,10)**2<6 and F(24,10)*F(9,10)/(F(24,10)-1)<F(8,5)
    # Central and tail Gaussian density bounds, by squaring.
    assert decay(F(1,4))[0]/(2*PI)>F(35,100)**2
    lo,hi=decay(F(9,4))
    assert F(12,100)**2<lo/(2*PI)<hi/(2*pi)<F(13,100)**2
    assert 2*F(3,2)*F(12,100)/(1+F(9,4))>F(1,10)
    assert F(346,100)**2<12<F(347,100)**2
    x=F(346,100)*F(35,100)
    y=F(347,100)*F(13,100)
    assert x/(1+x)-y/(1+y)>F(22,100)
    # Min over t>=0 of t+b(a-ct)_+^2, including endpoint.
    a,b,c=F(22,100),F(225,1000),F(245,2)
    assert a/c-1/(4*b*c*c)>F(1,600)
    print("compression constants verified, angle sum <= 600 times entropy gap")
    q=F(1,600)
    assert decay(F(164,100)*4)[1]<q
    lower=1-2*q/(1-q)
    D1=4*PI/(F(346,100)*(1-q)**2*lower)
    D2=8*PI**2*(1+q)/(12*(1-q)**3*lower)
    assert 4/((1-q)*lower)<F(42,10)
    assert D1<4 and D2+q*D1**2<8
    assert 16*16*q**2<F(1,100)
    assert 665*F(42,10)==2793
    assert 2793*decay(F(164,100)*F(499,100))[1]<F(4,5)
    assert 2/((1-q)*lower)+4/(1-2*q)<7
    print("period, slope and curvature bounds verified, retained fraction > 1/5")


def enclosure(s):
    """Return nats. Q is the output second moment and v the Gaussian parameter.
    For u=2q cos(2 pi x/L), the cubic log series for 1+u has mean -q^2.
    All higher terms have absolute mean <=4q^4/(1-2q). The remaining
    harmonics change the log mean by <=2q^4/((1-q)min P).
    Thus |mean B + q^2| <= 7q^4 for q<=1/600. Set t=(Q-v)/v.
    Since -t^2/4 <= (log(1+t)-t)/2 <= 0, the loss differs from q^2
    by at most (7+64 Q^2)q^4.
    """
    Q=F(1+s)
    pi,PI=pi_bounds()
    left=Q-F(1,100)
    for _ in range(3):
        q2hi=decay(pi*pi*left/3)[1]
        left=max(left,Q-16*Q*Q*q2hi)
    q2lo=decay(PI*PI*Q/3)[0]
    assert F(0)<q2lo<=q2hi
    lo=q2lo-(7+64*Q**2)*q2hi**2
    hi=q2hi+7*q2hi**2
    assert lo>0 and hi-lo<lo/F(1000)
    return lo,hi


if __name__=='__main__':
    elementary()
    print("shortfall below limiting gain in nats per coordinate")
    for s in (4,6,10,16):
        lo,hi=enclosure(s)
        k=0
        while lo*10**k<10**6:
            k+=1
        print("s =",s,"interval [",(lo*10**k).__floor__(),",",
              (hi*10**k).__ceil__(),"] / 10^",k,sep=" ")
