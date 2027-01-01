"""Finite probabilities of sharing a bridge piece, using outward rational bounds.
Positions of the uniformly chosen heights are continuous in the strip, with replacement.
"""
from fractions import Fraction as F
from pathlib import Path
import csv,sys
def read():
    with open('results/strip_bounds.csv') as f:return list(csv.DictReader(f))
def show(x,hi):
    v=x*10**12
    a=-(-v.numerator//v.denominator) if hi else v.numerator//v.denominator
    return f'{a//10**12}.{a%10**12:012d}'
def moments(rows,n,hi):
    s='_hi' if hi else '_lo'
    B=[F(1)]+[F(r['B'+s]) for r in rows]
    I=[F(0)]+[F(r['I'+s]) for r in rows]
    den=F(rows[n-1]['B_lo' if hi else 'B_hi'])
    pieces=sum(B[i]*B[n-i] for i in range(n+1))/den-1
    gaps=[]
    for j in range(1,n+1):
        gaps.append(I[j]*sum(B[i]*B[n-i-j] for i in range(n-j+1))/den)
    # Two independently propagated enclosures of the expected number of pieces.
    pieces=(min if hi else max)(sum(gaps),pieces)
    values=[sum(F(k,n)**p*g for k,g in enumerate(gaps,1)) for p in (1,2,3,4)]
    return [pieces,*values]
def main():
    if not __debug__:raise RuntimeError('need assertions')
    rows=read()
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(['rows']+[key+s for key in ('pieces','one','two','three','four') for s in ('_lo','_hi')])
    for n in range(1,len(rows)+1):
        assert n==int(rows[n-1]['rows'])
        a=moments(rows,n,False);b=moments(rows,n,True)
        assert a[1]<=1<=b[1]
        assert all(0<x<=y for x,y in zip(a,b))
        w.writerow([n]+[show(value,upper) for pair in zip(a,b) for upper,value in enumerate(pair)])
if __name__=='__main__':main()
