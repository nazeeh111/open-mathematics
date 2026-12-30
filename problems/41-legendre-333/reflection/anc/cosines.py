"""An enclosure for 10^6 times each cosine at denominator 333.

Machin's identity and alternating series suffice. Each error is below 1.
"""
from fractions import Fraction as F
from math import factorial, isqrt


def atan(inv,n):
    return sum(F((-1)**k,(2*k+1)*inv**(2*k+1)) for k in range(n))


def table():
    lower = 16*atan(5,20)-4*atan(239,21)
    upper = 16*atan(5,21)-4*atan(239,20)
    pi=F(314159265358979323846,10**20)
    if not pi < lower < upper < pi+F(1,10**20):
        raise ValueError("pi bracket")
    vals=[]
    B=10**6
    for j in range(167):
        x=2*j*pi/333
        v=sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(18))
        bound=x**36/factorial(36)+F(1,10**20)
        z=int((B*v+F(1,2))//1)
        if abs(z-B*v)+B*bound>=1:
            raise ValueError("cosine bracket")
        vals.append(z)
    return vals+vals[-1:0:-1]


if __name__=="__main__":
    print(isqrt(668*10**12)+333)
    print(*table())
