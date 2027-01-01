"""Differentiate the arch moments in height and score crossing estimates.
The original height experiment used no such polymer inputs. This is retrospective.
"""
from fractions import Fraction as F
import csv,sys
from math import comb
from arch_check import read,interval
from intervals import D,box
from neighbors import fmt

def show(t):return [fmt(F(t.l,D),False,17),fmt(F(t.h,D),True,17)]
def run(series):
    rows=read(series)
    assert 5<=len(rows)<=132 and all(int(v['rows'])==i for i,v in enumerate(rows,1))
    M=[None]+[interval(r['lo'],r['hi']) for r in rows]
    old=read('results/arch_moments.csv')
    for r in old:
        if int(r['rows'])<=len(rows):assert rows[int(r['rows'])-1]==r
    C=(2+box(2).root()).root()/2
    factor=16*C/(3*box(3).root())
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(['height','differences','estimate_lo','estimate_hi','measured_lo','measured_hi','relative_error_lo','relative_error_hi'])
    for r in read('results/level_masses.csv')[:len(rows)-4]:
        n=int(r['height'])
        B=interval(r['B_lo'],r['B_hi'])
        f=box(0)
        for k in range(1,5):
            # Sum (-1)^(k+1) Delta^k / k as a linear combination.
            f+=sum(((-1)**(j+1)*comb(k,j)*M[n+j] for j in range(k+1)),box(0))/k
            est=f*factor
            err=est/B-1
            w.writerow([n,k,*show(est),*show(B),*show(err)])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    run(sys.argv[1] if len(sys.argv)>1 else 'results/arch_series.csv')
