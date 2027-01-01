"""Full spin-state transfer on the infinite strip. Independent of the walk solvers.
Compute the actual four-spin expectation and both same-boundary means separately.
"""
from __future__ import annotations
import math,csv,sys
import numpy as np

def models():
    # Independently enter the public relative rates. The spin transfer gets no predictions.
    a=np.array([8.,5.,7.,3.,8.,6.])
    b=np.array([0.,6.,4.,9.,11.,5.])
    z=np.array([9.,3.,10.,4.,2.,9.])
    J=np.arcsinh(np.sqrt((b+2*z)/a))/2
    K=np.arctanh(np.sqrt((b/(b+2*z))[1:]))
    yield 'original',J,K
    yield 'shuffle',J[[3,0,5,1,4,2]],K[[2,3,1,4,0]]
    v=K.copy();v[2]=math.atanh(math.tanh(v[2])/2)
    yield 'weak',J,v
    yield 'insert',np.insert(J,4,J[3]),np.insert(K,3,K[1])

class Ising:
    def __init__(self,J,K):
        h=len(J);assert h==1+len(K)
        s=(2*((np.arange(2**h)[:,None]>>np.arange(h))%2)-1).astype(float)
        self.s=s
        horizontal=(s*J[None,:])@s.T
        vertical=(s[:,1:]*s[:,:-1])*K[None,:]
        even=vertical[:,1::2].sum(1)
        odd=vertical[:,0::2].sum(1)
        T=np.exp(horizontal+.5*even[:,None]+.5*odd[None,:])
        L,d,R=np.linalg.svd(T,full_matrices=False)
        self.vec=[np.abs(L[:,0]),np.abs(R[0])]
        self.transfer=[T.T/d[0],T/d[0]]
        assert d[0]>d[1]
        for j in range(2):
            assert np.max(abs(self.transfer[j]@self.vec[j]-self.vec[1-j]))<4e-14
    def moment(self,marks):
        # Marks are pairs (column, row). Edges of the strip are rows 0 and -1.
        hi=max(i for i,j in marks)
        x=self.vec[0].copy()
        for i in range(hi+1):
            for q,j in marks:
                if q==i:x*=self.s[:,j]
            if i<hi:x=self.transfer[i%2]@x
        return float(x@self.vec[hi%2])

def records():
    for name,J,K in models():
        h=len(J)
        I=Ising(J,K)
        for t in range(h%2,18,2):
            low=[(0,0),(2,0)]
            high=[(t,-1),(t+2,-1)]
            a=I.moment(low)
            b=I.moment(high)
            c=I.moment(low+high)
            pair=I.moment([low[0],high[0]])
            yield (name,h,t,pair,a,b,c,c-a*b)

if __name__=='__main__':
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('case rows offset spin lower upper four connected'.split())
    out.writerows(records())
