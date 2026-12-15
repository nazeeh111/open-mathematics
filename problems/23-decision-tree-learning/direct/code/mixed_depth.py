"""Check the proceedings constants using alternating binomial bounds, no simulation."""
from fractions import Fraction as F
from math import comb

def enclose_zero(t,q,N=12):
    # (1-q)^t. After degree N all subsequent magnitudes decrease.
    assert N % 2 == 0 and t>=N+1 and t*q<=1
    hi=sum((-q)**j * comb(t,j) for j in range(N+1))
    return hi-q**(N+1)*comb(t,N+1),hi

def check():
    h=2**18
    w=21
    u=F(1,2**w)
    p=F(1,2**23)
    eps=p/4096
    eta=p/2**44
    # Literal conjunction costs, evaluating even unreachable later gates as an upper bound.
    mean=(2*(1-p) + p*(2*(1-u)*12*h+h))
    D=23+12*h*w
    n=D+h*h
    assert mean<3 and 252*h<=D<=254*h and 2**36<n<2**37
    lo,hi=enclose_zero(4*h,u)
    base,top=enclose_zero(8*h,u)
    gate=1-(1-u)**4
    assert F(1,2)<=lo<=hi<F(2,3)
    assert F(1,4)<base<=top<F(3,4)
    assert gate>=3*u
    # Compare the flip influences after dividing by the chance of reaching that layer.
    assert 4*u*(1-u)**3 < gate
    assert 4*2*u*enclose_zero(8*h-1,u)[1] < gate
    assert 4*max(gate,2*u)<1  # guards
    # Theorem 1.1, Lemmas 4.4, 4.5. Check even the larger flip score.
    j=24
    max_score=p*max(gate,2*u)/2
    cost=p*h*(1-hi)/2
    assert cost>eps*D and p*(1-hi)/2>eps
    assert 2*max_score<min(2*eps/(j*mean),cost/(j*D*mean))
    assert eps/D>0 and (p*(h/2+12*h*w*u))/D < p/32
    assert (eps*D)/(p*lo*gate/2) < F(2,3)*h*h
    # base-e constants bounded by 3, all logarithms in bits.
    for power,tol,factor,limit in [(1,eps,1,39),(4,eps,1,39),(4,eta,2,72)]:
        assert max(3*mean*factor/(tol*D),3) < 2**limit
        assert power*mean*D*limit < h*h-2
    assert mean*D*39+1<F(h*h,3)
    assert u*p/(38400*eta)>200 and 4*n*(1+384*100*n/(u*p))<n**5
    print(f'dimension {n}, comparison depth {D}, mean upper {float(mean):.9f}, conditioned mean lower {float(h*(1-hi)):.5f}')
    print(f'resampling score <= {float(max_score):.9g}, predicted floors >= {float(2*eps/(j*mean)):.9g}, {float(cost/(j*D*mean)):.9g}')
    print(f'split log2 caps < {4*3*D*39} and {4*3*D*72}, log2 leaves needed > {h*h-1}')
if __name__=='__main__':
    check()
