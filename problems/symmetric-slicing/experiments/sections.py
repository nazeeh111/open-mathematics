"""Exact central sections of unit cubes. Only the displayed logs are floating point."""
from math import comb, factorial, log, pi, sqrt
from fractions import Fraction as F


def section(n):
    # y_i=x_i+1/2. For a j-fold upper-bound violation shift those
    # variables by one. The remaining simplex sum is w/2.
    assert n>=2
    a=b=0
    for j in range(n//2+1):
        w=n-2*j
        v=(-1)**j * comb(n,j) * w**(n-1)
        a+=v
        # On the simplex E y_1^2 = w^2/(2n(n+1)).
        # The shift contributes (j/n)*(1+w/n). Clear 2 n^2(n+1).
        b+=v*(n*w*w + 2*j*(n+1)*(n+w))
    p=F(a,2**(n-1)*factorial(n-1))
    variance=F(b,2*n*n*(n+1)*a)-F(1,4)
    eigenvalue=variance*n/(n-1)
    assert p>0 and eigenvalue>0
    return p,eigenvalue


def check():
    assert section(2)==(1,F(1,6))
    assert section(3)==(F(3,4),F(5,48))
    print("dimension    m*(normalized density-1)     m*H(cube_1)-H(section)")
    for m in (2,3,4,7,16,31,64,127,256,511,1024):
        p,v=section(m)
        # The ratio uses intrinsic volume and covariance on the
        # hyperplane. The power comparison is exact.
        if m<=256:
            assert m*p*p >= (12*v)**(m-1)
            assert (m*p*p == (12*v)**(m-1))==(m==2)
        z=sqrt(2*pi*m/12)*float(p)
        gain=log(12)/2-log(float(p)*sqrt(m))+(m-1)*log(float(12*v))/2
        print(f"{m:6d} {m*(z-1):25.8f} {gain:27.8f}")
        if m>=64:
            assert abs(m*(z-1)+.15)<.2/m
            assert abs(gain-(log(2*pi)/2+.3))<1/m
    print("targets          -0.15000000                   %.8f" % (log(2*pi)/2+.3))


if __name__=="__main__":
    check()
