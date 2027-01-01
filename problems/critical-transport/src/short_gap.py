"""Rational certificates of a microscopic difference for all five limiting rules."""
import csv,sys
from fractions import Fraction as F
from intervals import Box,box,pi,D,floor,ceil
from angle_score import limits,show

def gamma(k):
    # Gamma(k/8), k=5 or 9. Taylor bounds through u=2 and a tail
    # majorized by integral_{256}^infty t exp(-t)dt.
    assert k in (5,9)
    t=F(8*2**k);s=F(0)
    for i in range(1001):
        s+=t/(k+8*i)
        if i==999:lo=s
        t*=-F(256,i+1)
    hi=s+257*F(3,8)**256
    assert lo>0 and lo<hi<lo+F(1,10**55)
    return Box(floor(lo*D),ceil(hi*D))

def one_row():
    one=box(1);two=box(2);three=box(3);r=three.root()
    J=2*gamma(5)/(pi.root()*gamma(9))
    B=limits()[1]
    yield 'polymer',2*(two.root()-1),B
    for k,a,b in (('blend',6,2),('walk',0,5),('magnet',10,0)):
        # S_1(t) = x^|t| and G_1(t) = y^|t| / sqrt(5) on odd offsets.
        x=one/r;y=(3-box(5).root())/2
        z=(x**a*y**b).root(8)
        first=2*z/((1-z*z)*((box(5).root())**b).root(8))
        w=two/r
        constant=(r**a*(two/3)**b*w**(a+b)/(w**8)*(one/2)**a*(pi/4)**b).root(8)*J
        yield k,first,constant
    yield 'total',(r**3*(two/5)).root(4),(r**3*(two/3)).root(4)
    yield 'power',one,one

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(['rule','first_lo','first_hi','asymptotic_lo','asymptotic_hi','ratio_lo','ratio_hi'])
    for key,f,B in one_row():
        z=f/B
        if key=='polymer':ref=z
        else:assert z.l>ref.h
        assert z.h-z.l<10**5
        w.writerow([key,*show(f),*show(B),*show(z)])
