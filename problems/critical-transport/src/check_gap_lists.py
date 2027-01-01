"""Enumerate every composition of 16, independently of the largest-part recurrence.
Take the exact decimal lower endpoint of each single polymer mass as a perturbation
within its interval. The marked-list implementation uses integer arithmetic.
"""
from fractions import Fraction as F
import csv

def rows(name):
    with open('results/'+name+'.csv') as f:return list(csv.DictReader(f))
def main():
    if not __debug__:raise RuntimeError('assertions required')
    n=16
    for r in (1,2):
        # Store U_j and f_j at the integer scale 10^(22*r*j) so scales multiply.
        w=[1]
        for j,row in enumerate(rows('level_masses')[:n],1):
            assert int(row['height'])==j
            z=F(row['B_lo'])**r*10**(22*j*r)
            assert z.denominator==1
            w.append(z.numerator)
        f=[0]
        for j in range(1,n+1):
            f.append(w[j]-sum(f[i]*w[j-i] for i in range(1,j)))
        assert min(f[1:])>0
        hist=[0]*(n+1);count=0
        for mask in range(1<<(n-1)):
            last=largest=0;product=1
            for k in range(1,n+1):
                if k==n or mask&(1<<(k-1)):
                    gap=k-last;last=k
                    product*=f[gap]
                    if gap>largest:largest=gap
            hist[largest]+=product;count+=1
        assert sum(hist)==w[n] and count==2**(n-1)
        ref=[z for z in rows('root_measured') if int(z['rows'])==n and int(z['copies'])==r]
        assert len(ref)==n+1
        for j,x in enumerate(ref):
            assert int(x['maximum'])==j
            y=F(sum(hist[:j+1]),w[n])
            assert F(x['cdf_lo'])<=y<=F(x['cdf_hi'])
        print(count,'gap lists checked at 16 rows for copy count',r)
if __name__=='__main__':main()
