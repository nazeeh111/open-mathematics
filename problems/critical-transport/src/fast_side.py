"""Stable, elementary evaluation using reflection of one hypergeometric series.
Proof and truncation bound in the side measurement section of the paper.
"""
from math import gamma
import numpy as np
def helper(s,n):
    v=1.
    for j in range(n-1,-1,-1):
        v=1+s*v*((3*j+4)/(3*j+5))
    return v
B=gamma(2/3)*gamma(5/3)/gamma(4/3)
def missing(s):
    """Return 1 - rho. Fast path for small s as in the length test."""
    assert np.min(s)>0 and np.max(s)<=1
    if np.max(s)<=.02:
        return B*np.cbrt(s)/(1-s)**(2/3)-s*helper(s,12)
    q=np.minimum(s,1-s)
    v=helper(q,58)
    return np.where(s>.5,s*v,B*np.cbrt(s)/(1-q)**(2/3)-s*v)
def main():
    import csv
    rows=list(csv.DictReader(open('results/side_forecasts.csv')))
    v=np.array([float(t['sigma']) for t in rows]);ref=np.array([float(t['rho']) for t in rows])
    e=float(np.max(abs(1-missing(v)-ref)))
    assert e<1.e-12,e
    print(len(v),'independent correlation evaluations, maximum difference',e)
if __name__=='__main__':main()
