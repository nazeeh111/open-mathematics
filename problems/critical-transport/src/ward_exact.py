"""Integer certificates of negative infinitesimal restriction weights on whole intervals.
Input locations are candidates, no floating point evaluation is accepted in the proof.
"""
from fractions import Fraction as F
from pathlib import Path
from math import factorial
import csv,sys
D=1<<92
def coefficients(x):
    n=len(x);N=1<<n
    assert n>=2 and len(set(x))==n and min(map(abs,x))>0
    edge={(i,j):D*x[j]**2//(x[i]-x[j])**2 for i in range(n) for j in range(n) if i!=j}
    m=min(edge.values())
    assert m>n
    # A[mask][j] is the numerator for one chain ending at j. Each chain has |mask|-1 factors.
    A=[[0]*n for _ in range(N)]
    for i in range(n):A[1<<i][i]=1
    for s in range(1,N):
        for j,p in enumerate(A[s]):
            if not p:continue
            v=N-1-s
            while v:
                bit=v&-v;i=bit.bit_length()-1
                A[s|bit][i]+=p*edge[j,i];v-=bit
    B=[sum(row) for row in A]
    # C[S][k] sums products of k chains over partitions of S. Single out the first element.
    C=[[1]]
    for s in range(1,N):
        acc=[0]*(1+s.bit_count())
        acc[1]=B[s]
        base=s&(s-1);v=base
        while v:
            f=B[s-v]
            for k,p in enumerate(C[v][1:],2):acc[k]+=f*p
            v=(v-1)&base
        C.append(acc)
    assert C[-1][n]==1
    # Every term has exactly n-k edges. Each real edge weight lies between a/D and
    # (a/D)(1+1/m). Bound the relative error once for the whole product.
    return [(F(v,D**(n-k)),F(v*(m+1)**(n-k),(D*m)**(n-k))) for k,v in enumerate(C[-1])]

def mul(a,c,d):
    v=[F(0)]*(len(a)+1)
    for i,x in enumerate(a):v[i]+=c*x;v[i+1]+=d*x
    return v
def bounds(C,a,b):
    # Coefficients in t after h=(a+b*t)/(1+t), multiplying by (1+t)^n.
    n=len(C)-1
    lo=[F(0)]*(n+1);hi=lo.copy()
    base=[F(1)]
    for k,(p,q) in enumerate(C):
        row=base
        for _ in range(n-k):row=mul(row,1,1)
        for i,x in enumerate(row):
            lo[i]+=x*(q if x<0 else p)
            hi[i]+=x*(p if x<0 else q)
        base=mul(base,a-k,b-k)
    return lo,hi
def certify(C,a,b,depth=0):
    L,U=bounds(C,a,b)
    if max(U)<0:return 1,max(U)
    if U[0]>=0 or U[-1]>=0 or depth>10:
        raise ValueError((str(a),str(b),float(U[0]),float(U[-1]),float(max(U))))
    m=(a+b)/2
    i,w=certify(C,a,m,depth+1);j,z=certify(C,m,b,depth+1)
    return i+j,max(w,z)
def main(limit=13):
    prev=F(1,2)
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('n from_numerator to_numerator denominator subintervals max_coefficient_upper_times_1e22'.split())
    for r in csv.DictReader(open('results/ward_candidates.csv')):
        n=int(r['n'])
        if n>limit:break
        x=list(map(int,r['points'].split()))
        assert len(x)==n
        h=F((F(r['proposal'])*10**6).__floor__()-1,10**6)
        assert prev<h<F(5,8)
        c=coefficients(x)
        # The 5/8 expansion must be positive even on the rounded witnesses.
        assert bounds(c,F(5,8),F(5,8))[0][0]>0
        count,err=certify(c,prev,h)
        upper=(err*10**22).__ceil__();assert upper<0
        out.writerow([n,int(prev*10**6),int(h*10**6),10**6,count,upper]);sys.stdout.flush()
        prev=h
if __name__=='__main__':main(*map(int,sys.argv[1:]))
