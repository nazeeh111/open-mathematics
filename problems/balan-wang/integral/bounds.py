"""Certified lower bounds on the largest primitive integer minor.

The methods use integer arithmetic, rational comparison and a strict
Machin lower bound on pi. The displayed bounds do not use an asymptotic
sphere packing theorem. No input matrix is required.
"""
from fractions import Fraction as F
from math import comb, factorial, isqrt
from pathlib import Path
from functools import lru_cache
import argparse

HERE = Path(__file__).resolve().parent


def require(ok,msg):
    if not ok:
        raise ValueError(msg)


def atan_reciprocal(q,n):
    return sum(F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(n))


# 16 atan(1/5) - 4 atan(1/239). Even truncation is low, odd is high.
PI = (16*atan_reciprocal(5,24)-4*atan_reciprocal(239,7))
# Truncate downward to shorten all subsequent integer powers.
PI = F(int(10**28*PI),10**28)


@lru_cache(maxsize=256)
def ball_sq(r):
    require(type(r) is int and r>=1,"positive dimension")
    if not r%2:
        return PI**r/factorial(r//2)**2
    k = (r-1)//2
    return 4*PI**(2*k)*(4**k*factorial(k))**2/factorial(2*k+1)**2


def agreement_sq(r,n):
    require(type(r) is int and type(n) is int and n>=r>=2,"dimensions")
    radius2 = n*(F(9*n*n,125*r*r)-F(1,12))
    if radius2<=0:
        return F(0)
    return ball_sq(r)*radius2**r/((n-r+1)**2*comb(n,r))


def packing_sq(k,t):
    require(type(k) is int and type(t) is int and k>=1 and t>=1,"rank and surplus")
    return F(4,(k+2)**2)*ball_sq(k)*F(t+1,2)**k/comb(k+t,k)


def ceil_sqrt(x):
    require(x>=0,"nonnegative input")
    y = isqrt(x.numerator//x.denominator)
    return y+int(y*y<x)


def best(r,n):
    """Compare the full agreement estimate with all contracted packing ranks."""
    v = agreement_sq(r,n)
    t = n-r
    if not t:
        return 1,0,0,1
    # For fixed k the ratio (t+1)^k/binom(k+t,k) increases with t.
    h,k = max((packing_sq(i,t),i) for i in range(1,r+1))
    return max(1,ceil_sqrt(v)),k,ceil_sqrt(h),max(1,ceil_sqrt(max(v,h)))


def constants():
    require(PI>F(314,100),"Machin bound")
    for r in (3,4):
        require(ball_sq(r)*factorial(r)*F(9,125)**r*16**(r-1)>r*r,"base cases")
    require((32*PI*F(9,125))**2*F(4,5)>F(5,3)**2,"two-step increase")


def table():
    lines = ["rank,rows,agreement_lower,packing_rank,packing_lower,certified_height_lower"]
    for r,n in [(4,7),(8,15),(16,31),(24,47),(32,63),(64,127),(128,255),
                (3,1000),(4,1000),(8,1000),(16,1000),(32,1000),(64,1000)]:
        lines.append(",".join(map(str,(r,n,*best(r,n)))))
    return "\n".join(lines)+"\n"


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("rank",type=int,nargs="?")
    p.add_argument("rows",type=int,nargs="?")
    g = p.add_mutually_exclusive_group()
    g.add_argument("--check",action="store_true")
    g.add_argument("--table",action="store_true")
    z = p.parse_args()
    constants()
    if z.check or z.table:
        require(z.rank is z.rows is None,"table takes no dimensions")
        if z.check:
            require(table()==(HERE/"bounds.csv").read_text(),"published table")
            print("Verified finite height bounds and the uniform constants.")
        else:
            print(table(),end="")
    else:
        v,k,w,h = best(z.rank,z.rows)
        print("Agreement bound",v)
        print("Contracted packing bound",w,"at rank",k)
        print("Maximum primitive minor at least",h)
