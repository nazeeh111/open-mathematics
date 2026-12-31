"""Scalar checks on the structural and order comparisons for projected samples."""
from fractions import Fraction as Q
from math import comb, factorial, log


def sinc_power(a):
    return Q(sum((-1)**j*comb(2*a,j)*(a-j)**(2*a-1)
                 for j in range(a)), factorial(2*a-1))


def check():
    v=sum(sum((-1)**i*comb(j,i)*sinc_power(i+1)
              for i in range(j+1))/j for j in range(1,5))
    assert v==Q(55481,103680)>Q(53,100)
    print("sinc integral four-term bound",v,"endpoint derivative at least",v-Q(1,2))
    # A uniform unit interval convolved with a second of width t has
    # two ramps of base t and a central plateau of length 1-t.
    for t in (Q(1,1000),Q(1,10),Q(1,3),Q(1,2),Q(1)):
        for p in (2,3,4,8):
            power=1-t+2*t/(p+1)
            assert power==1-t*Q(p-1,p+1)
            # The p gap has the opposite sign to the normalized power.
            sign=power**2*(1+t*t)**(p-1)-1
            if p==2:
                assert sign<0
                assert power==1-t/3
            if t==1:
                assert sign==0 if p==3 else (sign>0)==(p>3)
    left,right=1.5,1.6
    for _ in range(50):
        p=(left+right)/2
        if log(p)/(p-1)>log(6)-1:
            left=p
        else:
            right=p
    assert 1.56852<left<right<1.56854
    print("five trapezoids, four orders, order 3 tie and order 4 reversal at equal weights")
    print("sufficient high-order threshold %.7f" % left)


if __name__=="__main__":
    check()
