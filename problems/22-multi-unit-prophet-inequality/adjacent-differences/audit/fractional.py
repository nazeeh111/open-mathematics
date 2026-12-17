"""A non-monotone interpolation, without compact or escaping laws at theta=3/4.

An independent Bernoulli(theta) determines whether a second iid draw is
offered. Only the first value has been seen when its acceptance must be decided.
There is one selection. Ratios are infima over known iid laws at each theta.
"""
from fractions import Fraction as Q


def test():
    # At theta=1, normalize EX=1 and s=E min(1,X).
    # Online=2-s, offline<=2-s*s by integrating the squared survival over [0,1].
    # 20(2-s)-17(2-s*s)=17(s-10/17)^2+2/17. Thus v(1)>17/20.
    assert Q(6)-Q(100,17)==Q(2,17)
    # At theta=3/4, probability 4/5 at or above 3/4 and mean excess 2/5.
    theta=Q(3,4)
    p,rho=Q(4,5),Q(1,100)
    mu=[(0,1-p),(theta,p-rho),(theta+Q(2,5)/rho,rho)]
    mean=sum(x*q for x,q in mu)
    assert mean==1 and all(q>0 for x,q in mu)
    online=sum(q*max(x,theta*mean) for x,q in mu)
    prophet=(1-theta)*mean+theta*sum(q*p*max(x,y) for x,q in mu for y,p in mu)
    assert online==Q(23,20) and online/prophet<Q(17,20)
    print("Known law",mu)
    print("Online",online,"prophet",prophet,"ratio",online/prophet)
    print("Strictly below 17/20, a lower bound at two guaranteed draws.")
    print("This tests a proposed interpolation only. Both integer endpoints are ordered.")


if __name__=='__main__':
    test()
