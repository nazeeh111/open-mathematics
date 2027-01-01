"""Reproduce the width change with scalar fractions. No other packages or files.
q is (the variance needed to go up one more level minus one) divided by ten.
Each step q -> 1 + rho*q adds q to the running sum. A pair 4,1/4
increases q by 5/4, and the two new q's sum to 9/4 + 5*q_before.
"""
from fractions import Fraction as F
from math import sqrt

def alternating(q,n):
    return q+F(5,4)*n,n*(F(9,4)+5*q)+F(25,8)*n*(n-1)

def variance(rows,half):
    assert rows%2==1 and 0<=2*half<rows
    left=(rows-1-2*half)//4
    right=(rows-1)//2-half-left
    q,s=alternating(F(1),left)
    for rho in (4,F(1,4)):
        for _ in range(half):
            q=1+rho*q
            s+=q
    _,r=alternating(q,right)
    return rows+10*(1+s+r)

if __name__=='__main__':
    h=4**12+1
    a,b=variance(h,0),variance(h,24)
    assert a==2199023618359307
    assert b==F(3461522525299147851446981638437266821,140737488355328)
    assert 3344**2*a<b<3345**2*a
    print('Rows',h,'   Seams in reordered block',48)
    print('Alternating variance',a)
    print('Reordered variance',b)
    print('Standard deviation multiplier',sqrt(b/a))
