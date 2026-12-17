"""A second evaluation of the three-value test.

This script uses slot deficits, the absolute deviation of the number of
top offers, a positive Gaussian series and a separate arctangent identity.
All comparisons are over integers or rational numbers.
"""
from fractions import Fraction as Q
from math import isqrt


def check(x):
    if not x:
        raise ArithmeticError('three-value replay')


def atan(n):
    s = sum(Q((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(64))
    return s, s + Q(1, 129*n**129)


a,b = atan(2)
c,d = atan(3)
U = 10**36


def positive_series(z, offset):
    term = total = Q(1)
    for j in range(1, 34):
        ratio = z*z / (2*j+offset)
        total += term*ratio
        term *= ratio
    check(2*ratio < 1)
    return total, total+term


def certificate(x):
    L = Q(isqrt((U*U/(8*(b+d)))//1),U)
    R = Q(1+isqrt((U*U/(8*(a+c)))//1),U)
    e,f = positive_series(x,0)
    g,h = positive_series(x,1)
    low,high = L/f,R/e
    p,q = Q(1,2)-x*high*h,Q(1,2)-x*low*g
    check(0<p<q<Q(1,2) and 0<low<high)
    # Return derivative numerator / 2 and objective.
    return ((x*low+(1+x*x)*p-Q(1,2),x*high+(1+x*x)*q-Q(1,2)),
            ((1-2*q)/(4*x)+(x*p-high)/2,(1-2*p)/(4*x)+(x*q-low)/2))


def compare(r):
    m, h = 16*r, 8*r-5
    slots = 2*r*r
    count = 2*slots
    # Difference between twice the number of available slots and value.
    penalty = [0]
    mult = 1
    for i in range(1,count+1):
        now = [0]
        for k in range(1,min(i,slots+1)):
            left,right = penalty[k-1],penalty[k]
            now.append(h*(left+right)+10*min(left+mult,right))
        mult *= m
        if i<=slots:
            now.append(i*mult)
        penalty = now
    # Number H of offers of value two. Offline deficit is E |H-k|.
    mass = (m-h)**count
    tot,loss = mass,slots*mass
    for i in range(1,count+1):
        mass,rest = divmod(mass*(count+1-i)*h, i*(m-h))
        check(not rest)
        tot += mass
        loss += abs(i-slots)*mass
    check(tot==mult and loss<penalty[-1]<count*mult)
    return (10**9*2*r*(penalty[-1]-loss))//(count*mult-loss)


if __name__=='__main__':
    l = Q(124685867462460,10**14)
    r = l + Q(2,10**14)
    (dl,du),(ml,mu) = certificate(l)
    check(dl>0>certificate(r)[0][1])
    upper = mu + du*(r-l)/(2*l*l)
    check(132447139880686180250663 < 10**24*ml < 10**24*upper <
          132447139880686180250664)
    check(compare(1)==129424254)
    print('Maximum verified between adjacent multiples of 1e-24.')
    lo,hi = certificate(Q(5,4))[1]
    check(132446656380 < 10**12*lo < 10**12*hi < 132446656381)
    print('Independent objective and derivative bounds verified.')
    expected = [129424254,145820277,143673686,141636497,139048934,
                137567164,136621785,135968894]
    for index,r in enumerate([1,2,3,4,6,8,10,12]):
        x = compare(r)
        check(x==expected[index])
        print('D',r,'loss floor at 1e-9',x,flush=True)
    print('All independent integer deficits verified.')
