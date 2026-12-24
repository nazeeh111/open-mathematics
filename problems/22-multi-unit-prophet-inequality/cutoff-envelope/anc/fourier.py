"""Endpoint estimates for the Fourier bound at every intensity >= 50."""
from fractions import Fraction as Q
from math import comb, factorial

if not __debug__:
    raise SystemExit("enable assertions")


def moment(n):
    # Expand (1-u+u log u)^n.
    return sum(Q(comb(n,j)*comb(j,k)*(-1)**j*factorial(k),(1+j)**(1+k))
               for j in range(n+1) for k in range(j+1))


def gaussian(j,a):
    # Exact rational multiplier of 1/sqrt(pi*a) in
    # integral_0^infty t^j exp(-a*t^2) dt / pi.
    if j==0:
        return Q(1,2)
    return gaussian(j-2,a)*(j-1)/(2*a)


def exp_lo(u):
    return sum(Q(u)**i/factorial(i) for i in range(40))


def run():
    pl,pu = Q('3.1415'),Q('3.1416')
    a,b,c,d = moment(2)/2,moment(4)/24,moment(6)/720,moment(3)/6
    assert a == Q(7,108) and min(a,b,c,d)>0
    A = a-4*b
    e1 = -b*gaussian(2,a)+d**2*gaussian(4,a)/2
    e2 = c*gaussian(4,a)+b*d**2*gaussian(8,a)/2
    e3 = d*d*b*b*gaussian(12,A)/4
    assert e1 < 0 and e1**2 > Q('.0022')**2*pu*a
    assert e2**2 < Q('.115')**2*pl*a
    assert e3**2 < Q('2.4')**2*pl*A
    assert min(4*a-16*b,16*a-256*b) > Q('.18')
    assert exp_lo(3)>20 and (Q(4,5)-Q(1,4))/3 > Q('.18')
    # For t >= 2 and lambda >= 50, lambda*b*t^4*exp(-a*lambda*t^2)
    # decreases in both arguments.
    assert 4*a*50>2
    assert 1/exp_lo(9)+(1+50*b*16)/exp_lo(200*a) < Q('.00014')
    assert Q('.00014')/(2*pl*7) < Q('.000004')
    upper = (-Q('.0022')+Q('.115')/50+Q('2.4')/50**2)/50
    assert upper>0 and upper+Q('.000004') < Q('.000026')
    assert pl*Q('.14364')**2 > a
    print("Jump moments", *(moment(i) for i in range(1,7)))
    print("Fourier coefficients below -0.0022, 0.115, 2.4")
    print("For lambda >= 50 the normalized cost is below 0.143666")


if __name__ == "__main__":
    run()
