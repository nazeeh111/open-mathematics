"""Synthetic random-walk instrument. Produce eleven exact real Fourier readings.
No Ising inputs or Ising calculations. The three weights apply to up, down and level.
"""
from fractions import Fraction as Q
import sys,csv

RATES=((8,0,9),(5,6,3),(7,4,10),(3,9,4),(8,11,2),(6,5,9))

def solve(table,c):
    n=len(table)
    A=[[Q(0)]*(n+1) for _ in table]
    for i,(u,d,w) in enumerate(table):
        A[i][i]=u+d+w-w*(2*c*c-1)
        if i>0:A[i][i-1]=-d*c
        A[i][i+1]=(-1 if i<n-1 else 1)*u*c
    for j in range(n):
        p=A[j][j];assert p>0
        A[j]=[x/p for x in A[j]]
        for i in range(n):
            if i!=j:
                a=A[i][j]
                A[i]=[x-a*y for x,y in zip(A[i],A[j])]
    return A[0][-1]

if __name__=='__main__':
    writer=csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(['levels','cosine','reading'])
    for n in (5,6):
        for j in range(1,n+1):
            c=Q(j,n+1)
            writer.writerow([n,c,solve(RATES[:n],c)])
