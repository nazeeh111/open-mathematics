"""Rational certificates for Section 6, including a separate check on ordinary laws.

The direct lower bound uses a policy evaluated simultaneously on every height.
The direct upper bound uses one four-point law, maximizing over all online
decisions and summing the top two values over every word. These calculations
do not invoke any formulation of the threshold dual.
"""
from fractions import Fraction as F
from math import prod
from itertools import product

if not __debug__:
    raise SystemExit("enable assertions")

def equation(z):
    return 729*(2*z**3+3*z*z)**2-4*(3+9*z*z+2*z**3)**3

L=F(93365316980676836627063622,10**26)
U=F(93365316980676836627063623,10**26)

def polynomial():
    a=F(474142211035221964815516432,10**27)
    b=a+F(1,10**27)
    assert equation(a)<0<equation(b)
    assert 0<a and b**3+F(3,2)*b*b<1
    assert L<3/(3+2*b**3)<3/(3+2*a**3)<U

z=F(47414221103522196481551643,10**26)
p=F(76277870247393400022101855,10**26)

def lower():
    # Take at the first draw with probability a. If taken, use cutoff c
    # on the second draw. Accept the remaining draws whenever forced.
    a=3*z*z/(1+2*z**3/3)
    c=2*z/3
    assert 0<c<a<1
    # The three lines of the coverage have intercept r and slope s.
    # The tangent of 3q-q^3 at x is 2x^3+(3-3x^2)q. Both endpoints
    # suffice to compare two lines on [0,1].
    for r,s,x in [(0,3-a*c,0),(a*c,3-a-a*c,z),(a*(1+c),2-a-a*c,p)]:
        for q in [0,1]:
            assert r+s*q>=L*(2*x**3+(3-3*x*x)*q)
        if r==0:
            assert s>3*L
        else:
            assert r>2*L*x**3 and r+s>L*(2*x**3+3-3*x*x)

def ordinary(n):
    e=F(1,10**21)
    a=z/(1-p+z)
    law=[(0,1-p),(a,p-z),(1,z-e),(1+(1-a)/e,e)]
    assert 0<e<z<p<1 and 0<a<1
    assert sum(w for _,w in law)==sum(x*w for x,w in law)==1
    values=[0,0,0]
    for _ in range(n):
        values=[0]+[sum(w*max(values[j],x+values[j-1]) for x,w in law) for j in [1,2]]
    P=sum(sum(sorted(x for x,_ in seq)[-2:])*prod(w for _,w in seq)
        for seq in product(law,repeat=n))
    return values[2]/P

if __name__=='__main__':
    polynomial()
    lower()
    assert L<ordinary(3)<U and ordinary(4)<F(921,1000)
    print('Polynomial signs, policy lower bound and optimal four-atom-law upper bounds passed')
    print(L,'< v(2,3) <',U)
