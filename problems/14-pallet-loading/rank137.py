"""Exact costs of one and two nonnegative products for the width family.

Python 3.10+, standard library. Run python3 -B rank137.py.
Each term is a pair of sparse factors, column first. Values are integer.
Divide their sum of products by the common denominator returned alongside.
"""

from collections import Counter
from fractions import Fraction
from itertools import product


def dimensions(u):
    if type(u) is not int or u<2:
        raise ValueError('Expected an integer u >= 2.')
    return 60*u+17,13*u+4,3*u+1,4*u+1


def pairs(length,a,b):
    return [(i*a+j*b,i,j) for i in range(length//a+1)
            for j in range((length-i*a)//b+1)]


def single(u):
    W,H,a,b=dimensions(u)
    def marks(L):
        candidates=pairs(L,a,b)
        previous=0
        result=Counter()
        for cost,i,j in sorted(candidates):
            t=3*i+4*j
            if t>previous:
                result[cost-1]+=t-previous
                previous=t
        return result
    return 12,[(marks(W),marks(H))]


def double(u):
    W,H,a,b=dimensions(u)
    origins=pairs(W,a,b)
    A,B=Counter(),Counter()
    for k in range(137):
        x=k if u==2 else min(t for t,i,j in origins if 7*i+9*j>k)-1
        (A if k%9>=2 else B)[x]+=1
    P=Counter({a-1:7,H-a:7,2*a-1:5,H-2*a:5,2*a:1,H-2*a-1:1})
    Q=Counter({b-1:7,H-b:7})
    return 49,[(A,P),(B,Q)]


def check(ok):
    if not ok:
        raise ValueError('Failed an exact certificate test.')


def interval_sums(factors,length,w,full):
    for row in factors:
        check(all(type(i) is type(c) is int and 0<=i<length and c>0
                  for i,c in row.items()))
    # Moving an interval one cell to the right can only lower a sum
    # when it leaves a positive entry. The other axis is held fixed.
    starts=range(length-w+1) if full else {0}|{
        i+1 for row in factors for i in row if i+1<=length-w}
    return [tuple(sum(c for i,c in row.items() if x<=i<x+w)
                  for row in factors) for x in starts]


def verify(u,certificate,expected,full=False):
    W,H,a,b=dimensions(u)
    check(type(expected) in (int,Fraction) and expected>0)
    check(type(certificate) in (tuple,list) and len(certificate)==2)
    divisor,terms=certificate
    check(type(divisor) is int and divisor>0)
    check(type(terms) in (tuple,list) and len(terms)>0)
    # Use the same nonnegative integer factors for total and coverage.
    def factor(row):
        check(type(row) in (dict,Counter))
        data=dict.copy(row)
        check(all(type(i) is type(c) is int and c>0 for i,c in data.items()))
        return data
    check(all(type(pair) in (tuple,list) and len(pair)==2 for pair in terms))
    terms=tuple((factor(x),factor(y)) for x,y in terms)
    xs,ys=zip(*terms)
    check(sum(sum(C.values())*sum(R.values()) for C,R in terms)==divisor*expected)
    total=0
    for w,h in ((a,b),(b,a)):
        left=interval_sums(xs,W,w,full)
        right=interval_sums(ys,H,h,full)
        low=min(sum(x*y for x,y in zip(X,Y)) for X,Y in product(left,right))
        check(low==divisor)
        total+=len(left)*len(right)
    return total


if __name__=='__main__':
    for u in (2,3,4,5,6,7,8,9,10,11,15,30,1234,2**4096+91):
        full=u in (2,10)
        m=verify(u,single(u),65,full)
        n=verify(u,double(u),Fraction(454,7),full)
        if full:
            check(m==n)
        print('u',u if u<100000 else '4097-bit',
              'all starts' if full else 'critical starts',m,n)
    print('One term 65. Two terms 454/7.')
