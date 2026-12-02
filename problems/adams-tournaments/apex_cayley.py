"""Check the inertia of the centered symmetric endpoint kernel exactly."""
from collections import defaultdict
import sys

def leading_minors(matrix):
    """Leading principal determinants via fraction-free Gaussian elimination."""
    a=[row[:] for row in matrix]
    prev=1
    for k in range(len(a)):
        pivot=a[k][k]
        yield pivot
        if not pivot:
            return
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                numerator=pivot*a[i][j]-a[i][k]*a[k][j]
                a[i][j],remainder=divmod(numerator,prev)
                assert remainder==0
        prev=pivot

def main():
    result=defaultdict(lambda:[0,0])
    for line in sys.stdin:
        n,steps,*weights=map(int,line.split())
        assert len(weights)==n and weights[0]==0
        assert all(weights[d]==weights[-d] for d in range(n))
        # Gram matrix of -S on b_i=e_i-e_last, i=0,...,n-2.
        gram=[[weights[(n-1-i)%n]+weights[(j+1)%n]-weights[(j-i)%n]
               for j in range(n-1)] for i in range(n-1)]
        result[n][0]+=1
        for i,det in enumerate(leading_minors(gram)):
            if det<=0:
                result[n][1]+=1
                print('failed',n,steps,'minor',i+1,'det',det,'weights',*weights,flush=True)
                break
    for n,values in sorted(result.items()):
        print(n,*values)

if __name__=='__main__':
    main()
