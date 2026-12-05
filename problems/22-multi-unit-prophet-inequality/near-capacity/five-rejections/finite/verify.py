"""Rational finite bridge for the four-to-five rejection comparison."""
from fractions import Fraction as Q
from math import comb, ceil
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
OLD = run_path(str(HERE.parents[1] / "four-rejections/finite/verify.py"))
S, GRID = OLD["S"], OLD["GRID"]
survival, ceildiv = OLD["survival"], OLD["ceildiv"]


def capped(n, r, num, den, upper):
    """Bound S times the capped binomial expectation, rounding outward."""
    rest = den - num
    assert 0 <= num <= den and r <= n
    coeff = sum((r-j)*comb(n,j)*num**j*rest**(r-1-j) for j in range(r))
    residual = survival(rest,den,n-r+1,not upper)*coeff
    divisor = den**(r-1)
    return r*S-(residual//divisor if upper else ceildiv(residual,divisor))


def long_ratio(k, atoms, scale):
    n = k+5
    assert sum(l for _,l in atoms) <= n*scale and S%scale==0
    v = [0]*6
    for _ in range(n):
        old = v
        v = [0]+[old[j]+ceildiv(sum(
            lam*max(0, a*(S//scale)+old[j-1]-old[j]) for a,lam in atoms
        ),n*scale) for j in range(1,6)]
    prophet_lo = 0
    previous = 0
    for i,(value,_) in enumerate(atoms):
        layer = sum(lam for _,lam in atoms[i:])
        prophet_lo += (value-previous)*capped(n,5,layer,n*scale,False)
        previous=value
    expense = Q(sum(a*lam for a,lam in atoms),scale**2)
    denominator = k-expense+Q(prophet_lo,scale*S)
    assert denominator > 0
    return (k-expense+Q(v[5],S))/denominator


def short_passes(k, rates, ratio, boost, shift):
    n=k+4
    den=1000*n
    cuts=[[int(1000*r)*(n+boost) for r in row] for row in rates]
    assert all(r*1000==int(r*1000) for row in rates for r in row)
    assert len(cuts)==8 and all(len(row)==4 and min(row)>0 for row in cuts)
    tail=ceil(Q(max(max(row) for row in cuts),den))
    if tail>=n:return False
    pd=n*den
    visits={}
    live=[0,0,0,0,S]
    for t in range(n):
        row=cuts[min(len(cuts)-1,(len(cuts)*t+shift)//n)]
        cut=[0]+[pd if n-t<=j else row[j-1] for j in range(1,5)]
        for j in range(1,5):
            visits[cut[j]]=visits.get(cut[j],0)+live[j]
        live=[0]+[(live[j]*(pd-cut[j])+(live[j+1]*cut[j+1] if j<4 else 0))//pd
                  for j in range(1,5)]
    # Integrate min(z,a) using a sweep through the distinct quantile cutoffs.
    pieces=sorted((a*GRID,v) for a,v in visits.items())
    offset,slope,index=0,sum(visits.values()),0
    assert 0 < ratio < 1
    e,h=(1-ratio).as_integer_ratio()
    for i in range(tail*GRID+1):
        w=i*den
        while index<len(pieces) and pieces[index][0]<=w:
            a,v=pieces[index]
            offset+=a*v
            slope-=v
            index+=1
        cov=(offset+w*slope)//(GRID*pd)
        slack=GRID*(h*cov-(h-e)*capped(n,4,i,n*GRID,True))+S*e*(GRID*k-i)
        if slack<GRID*h*ceildiv(S,8*GRID**2):return False
    forced=4*S-sum(a*v for a,v in visits.items() if a<pd)//pd
    lower=S*(k-tail)+capped(n,4,tail*GRID,n*GRID,False)
    return h*forced*(n-tail)<=e*n*lower


def check(k,rates,atoms,scale):
    upper=long_ratio(k,atoms,scale)
    # A strict rational separator above the computed upper bound.
    target=Q((upper.numerator*10**9)//upper.denominator+1,10**9)
    for boost,shift in [(1,3),(0,4),(1,0),(2,1),(0,0),(2,0),(0,7)]:
        if short_passes(k,rates,target,boost,shift):return True
    return False


def main():
    if not __debug__:raise SystemExit("Run without -O.")
    short=run_path(str(HERE.parent/"four-savings/verify.py"))
    long=run_path(str(HERE.parent/"five-savings/verify.py"))
    for k in range(18,1700):
        assert check(k,short["RATES"],long["ATOMS"],long["SCALE"]), k
    print("Certified all 1682 capacities from 18 through 1699.")


if __name__=="__main__":main()
