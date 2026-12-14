"""Exact identities behind the reference suffix probabilities, via finite interpolation."""
from fractions import Fraction as F
from math import comb, factorial
from itertools import product
if not __debug__:raise RuntimeError("enable assertions")
def poly(q,p,j):
    t=q*j
    h=p+q
    true=sum(((i*q*h)**m-((i+1)*q*p)**m)/m for i in range(1,j) for m in range(1,4))
    a=q*p+(q*p)**2/2+(q*p)**3/3
    b=-p-q/2+(q+2*p)*q*q/12
    f=(q*q+3*q*p+3*p*p)/12
    g=(q+2*p)*(1-q*q-q*p-p*p)/6
    c=F(1,2)-(q+2*p)*q/4-p*p/2+q*q*f
    assert true==a+t*(b+t*(c+t*(g+t*f)))
    return 1
def exact(l,m,q):
    n=l+m
    p=F(l,n)
    z=(1-p)/q
    true=sum(comb(l+r-1,r)*p**l*(1-p)**r*q**(m-r) for r in range(m))
    base=F(l**l,factorial(l))
    for j in range(1,l+1):base*=1-F(j,n)
    for normal in (True,False):
        a=n*(z-1) if normal else n*(1/z-1)
        total=term=1
        for i in range(1,m+1):
            term*=a*(1-F(l+i,n))/(l+i)
            if normal:term*=F(l+i-1,i)
            total+=term
        assert term==0
        assert base*total*(q**m if normal else q*(1-p)**(m-1))==true
    return 1
if __name__=='__main__':
    # Both sides polynomial in p, q, j of respective degrees at most 3, 6, 4.
    print('log product polynomials agree at',sum(poly(F(q,9),F(p,11),j)
          for q,p,j in product(range(1,8),range(1,5),range(1,6))),'unisolvent points')
    print('both binomial expansions agree in',sum(exact(l,m,q) for l,m,q in
          product(range(1,8),range(1,40),[F(1,7),F(1,2),F(10,11)])),'finite examples')
