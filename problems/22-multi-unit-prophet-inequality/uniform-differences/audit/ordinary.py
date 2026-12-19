"""Independent check using ordinary four-value laws.

The online recursion takes the better action after seeing each value.
The prophet calculation counts the words with each histogram. The
expected rewards use exact fractions, with no limiting operation.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial, prod


def solve(k,n,c,u,v):
    e=Q(1,10**5)
    dist=[(0,(1-v)*(1-e)),(1,(v-u)*(1-e)),(2,u*(1-e)),(c/e,e)]
    if sum(p for _,p in dist)!=1 or any(p<=0 for _,p in dist):
        raise ArithmeticError('law')
    value=[Q(0)]*(k+1)
    for _ in range(n):
        value=[Q(0)]+[sum(p*max(old,x+value[j-1]) for x,p in dist)
                      for j,old in enumerate(value) if j>0]
    mass=prophet=Q(0)
    for counts in product(range(n+1),repeat=3):
        if sum(counts)>n:continue
        h=(*counts,n-sum(counts))
        multiplicity=factorial(n)//prod(map(factorial,h))
        w=multiplicity*prod(p**a for a,(_,p) in zip(h,dist))
        top=sorted((x for a,(x,p) in zip(h,dist) for _ in range(a)),reverse=True)[:k]
        mass+=w
        prophet+=w*sum(top)
    if mass!=1 or prophet<=0:
        raise ArithmeticError('prophet')
    return value[k]/prophet


if __name__=='__main__':
    for k,n,b in ((1,3,Q(83,100)),(1,6,Q(4,5)),(2,7,Q(179,200)),(3,10,Q(23,24))):
        c,u,v=(Q(1,2),Q(3,10),Q(1,2)) if n==3 else (Q(1,4),Q(1,10),Q(7,20))
        t=solve(k,n,c,u,v)
        if not 0<t<b:
            raise ArithmeticError('comparison')
        print('ordinary k',k,'N',n,'ratio',t,'<',b)
