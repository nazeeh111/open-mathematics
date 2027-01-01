"""Predict largest gaps with simple symmetric returns alone. Reads no tables.
Integer endpoint arithmetic at scale 10^48. The second power uses exact binomials.
"""
from math import comb,isqrt
import sys,csv
Q=10**48

def up(n,d):return -((-n)//d)
def show(v,hi,p=28):
    q=(up(v*10**p,Q) if hi else v*10**p//Q)
    return f'{q//10**p}.{q%10**p:0{p}d}'
def simple(n,r):
    assert r==1 or r==2
    a=comb(2*n,n)
    if r==1:
        u=isqrt((a*Q*Q)>>(2*n))
        return u,u+1
    return a*Q//(4**n),up(a*Q,4**n)
def first_returns(L,H):
    A=[(x+y)//2 for x,y in zip(L,H,strict=True)]
    B=[0];err=0
    for n in range(1,len(A)):
        v=A[n]*Q-sum(A[n-i]*B[i] for i in range(1,n))
        B.append((v+Q//2)//Q)
        assert B[-1]>0
        x=sum(H[n-i]*B[i] for i in range(1,n+1))-L[n]*Q
        y=H[n]*Q-sum(L[n-i]*B[i] for i in range(1,n+1))
        err=max(x,y,err)
    radius=up(2*err,Q)
    l=[0]+[u-radius for u in B[1:]]
    h=[0]+[u+radius for u in B[1:]]
    assert min(l[1:])>0 and sum(l)<=Q
    return l,h
def restricted(f,w,m,hi):
    # For n<=m there is no constraint on the height of a piece.
    a=list(w[:m+1])
    for n in range(m+1,len(w)):
        z=sum(f[i]*a[n-i] for i in range(1,m+1))
        a.append(up(z,Q) if hi else z//Q)
    return a
def law(r,masses):
    L,H=zip(*masses,strict=True)
    assert L[0]==H[0]==Q
    K,J=first_returns(L,H)
    cases=(16,32,64,128)
    def marked(f,z,n):
        return sum(f[k]*sum(z[i]*z[n-k-i] for i in range(n-k+1)) for k in range(n//2+1,n+1))
    out={n:[] for n in cases}
    for m in range(129):
        a,b=restricted(K,L,m,False),restricted(J,H,m,True)
        for n in cases:
            if m>n:continue
            x,y=a[n]*Q//H[n],up(b[n]*Q,L[n])
            if m==n:x=y=Q
            if m*2==n:
                low=marked(K,L,n)//(H[n]*Q)
                high=up(marked(J,H,n),L[n]*Q)
                assert max(low,Q-y)<=min(high,Q-x)
            assert 0<=x<=y<=Q and y-x<10**34,(n,m,x,y)
            if m:assert out[n][-1][0]<=y
            out[n].append((x,y))
    for n in cases:
        for m,(x,y) in enumerate(out[n]):
            yield [n,r,m,show(x,False),show(y,True)]
def emit(generator):
    if not __debug__:raise RuntimeError('assertions required')
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(['rows','copies','maximum','cdf_lo','cdf_hi'])
    for r in (1,2):w.writerows(law(r,[(Q,Q)]+[generator(n,r) for n in range(1,129)]))
if __name__=='__main__':emit(simple)
