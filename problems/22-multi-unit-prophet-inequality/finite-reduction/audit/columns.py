"""Alternate certification of the tilt using weights from zero, not from the mode."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("enable assertions")

U = 10**24
def root(x):
    return isqrt(x*U*U)

def exp_lo(x):
    # At positive x use a lower bound on the Taylor sum.
    w=U
    r=x.numerator*U//x.denominator
    for j in range(32,0,-1):
        w=U+r*w//(j*U)
    return F(w,U)

def check(M,z):
    # e^(−2.4/sqrt(M)), rounded up via a positive Taylor sum.
    x=F(12*U,5*(root(M)+1))
    y=exp_lo(x)
    step=-(-(U*y.denominator)//y.numerator)
    n=M+225
    discounts=[U]
    for j in range(n):
        discounts.append((step*discounts[-1]+U-1)//U)
    # Relative to the mass at zero, using an exact common denominator.
    a=1
    num=den=0
    for j in range(n+1):
        if j:
            a*=M
        num=num*max(1,j)+a*discounts[abs(j-M)]
        den=den*max(1,j)+a
    # Bound the missing tail by its largest possible discount.
    moment=F(num,den*U)+F(discounts[n-M],U)
    u=F(z*U,2**26*root(M))+F(1,10000)
    t=F(1,2)+F(24,5)*u
    # Compare the moment times exp(t) to one, using a geometric tail.
    assert 0<t<2
    a=F(1)
    hi=F(1)
    for j in range(1,21):
        a=a*t/j
        hi+=a
    hi+=a*t/(21-t)
    assert F(129,128)*moment*hi < 1,M

M=2
for row in Path(sys.argv[1]).read_text().splitlines():
    l,h,u=map(int,row.split())
    assert l==M and l<=h<=575
    for j in range(l,h+1):
        check(j,u)
    M=h+1
assert M==576
print("All 574 tilts passed using factorials and the mass at zero.")
