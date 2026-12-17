"""Separate rational evaluation of the Gaussian lower test.

There is no import of the main checker. Each interval uses the mean
of the clock density and a squared error bound. Gaussian areas use
alternating polynomials. The partition for the coupling is different.
"""
from fractions import Fraction as Q
from math import isqrt, factorial
from functools import lru_cache


P = 10**115
R = 10**49
N = 420
# P acts only on the unscaled exponential and its integral.
if 72**(N+1)*P >= factorial(N+1):
    raise ArithmeticError('Taylor precision')


def check(b):
    if not b:
        raise ArithmeticError('independent lower test')


def atan(d):
    t = sum(Q((-1)**i,(2*i+1)*d**(2*i+1)) for i in range(220))
    return t,t+Q(1,441*d**441)


a,b = atan(2)
d,e = atan(3)
K0 = Q(isqrt((P*P/(8*(b+e)))//1),P)
K1 = Q(1+isqrt((P*P/(8*(a+d)))//1),P)
check(K0 < K1 < Q(2,5))


def down(x):
    return Q((R*x)//1,R)


def up(x):
    return -down(-x)


@lru_cache(None)
def gaussian(x):
    # Tail probability followed by density.
    t = x*x/2
    check(0 <= t <= 72)
    p,q = t.numerator,t.denominator
    def series(d):
        u = P//(N*d+1)
        v = u+1
        for k in range(N,0,-1):
            h = P//((k-1)*d+1)
            m = k*q
            u,v = h-(p*v+m-1)//m, h+1-(p*u)//m
        return Q(u-1,P),Q(v+1,P)
    a,b = series(0)
    c,d = series(2)
    low = Q(1,2)-K1*x*d
    high = Q(1,2)-K0*x*c
    check(0 < low <= high and a > 0)
    return down(low),up(high),down(K0*a),up(K1*b)


pairs = [(Q(1,2),-12),(Q(6,5),-50),(Q(2),473),(Q(3),237),(Q(4),352)]


def first(n=4096):
    # On each interval [l,r] the mean of h²/(1+(h²-1)x)²
    # equals h²/((1+(h²-1)l)(1+(h²-1)r)).
    mass = price = 0
    for i in range(n):
        m = L = U = 0
        for h,w in pairs:
            left = n+(h*h-1)*i
            right = left+h*h-1
            c = w*(n*h)**2/1000
            m += c/(left*right)
            v,z = c/left**2,c/right**2
            L += min(v,z)
            U += max(v,z)
        check(0 < L <= m <= U)
        low = Q(isqrt((m*R**2)//1),R)
        check(0 < low)
        # sqrt(m)-E sqrt(X)=E (sqrt(X)-sqrt(m))²/(2 sqrt(m)).
        price += down(low-(U-L)**2/(8*low*L))
        mass += m
    check(mass==n)
    return down(K0*price/n)


def areas(z):
    # Signed combination of Gaussian stop losses and survival probabilities.
    q,r,d,e = gaussian(z)
    L = U = prob = 0
    for h,w in pairs:
        t,u,f,g = gaussian(h*z)
        c = w/(1000*(h*h-1))
        A = c*(h*d*t/g-r)
        B = c*(h*e*u/f-q)
        L += min(A,B)
        U += max(A,B)
        prob += w*(1-h*z*t/g)/1000
    check(0 < L <= U)
    return down(L),up(U),prob


def test():
    gain=first()
    n = 150
    pairs_z=[Q(i,n) for i in range(3*n+1)]
    cost=0
    for i,z in enumerate(pairs_z):
        width=gaussian(z)[1]
        excess=areas(z)[1]
        if i+1==len(pairs_z):
            t=Q(3)
        else:
            y=pairs_z[i+1]
            width-=gaussian(y)[0]
            excess-=areas(y)[0]
            freq=areas((y+z)/2)[2]/2
            low,high=0,8192
            while low+1<high:
                j=(low+high)//2
                if gaussian(Q(j,2048))[0]<freq:
                    high=j
                else:
                    low=j
            t=Q(low+high,4096)
        tail,_,_,density=gaussian(t)
        check(width>0 and excess>=0 and density>=t*tail)
        cost+=up(t*excess+2*width*(density-t*tail))
    print('Number of intervals',len(pairs_z))
    print('First term floor at 1e-10',gain*10**10//1)
    print('Coupling ceiling at 1e-10',-((-cost)*10**10//1))
    print('Lower bound floor at 1e-10',(gain-cost)*10**10//1)
    check(gain-cost > Q(3107,20000))
    print('Strict lower bound independently checked.')


if __name__=='__main__':
    test()
