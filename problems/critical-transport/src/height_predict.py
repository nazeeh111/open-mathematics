"""Predict unmeasured integrated height statistics from killed triangular walks only."""
import numpy as np
import math,sys,csv
from scipy.sparse import coo_matrix,eye
from scipy.sparse.linalg import splu

SIZES=(4,6,8,12,16,24,32,48,64)
def weights(k):
    j=np.arange(1,2*k-1)
    return np.column_stack((np.ones_like(j),np.sin(2*math.pi*j/(2*k-1))))/(2*k-2)
def solve(k):
    # Face centers with odd x+y, one horizontal step from either outer column.
    faces=[(x,y) for y in range(4*k-1) for x in range(1,4*k-2) if (x+y)%2]
    idx={f:i for i,f in enumerate(faces)}
    n=len(idx)
    a,b=zip(*((i,idx[x+u,y+v]) for (x,y),i in idx.items()
              for u,v in ((2,0),(-2,0),(1,1),(1,-1),(-1,-1),(-1,1)) if (x+u,y+v) in idx))
    K=eye(n,format='csc')-coo_matrix((np.full(len(a),1./6),(a,b)),shape=(n,n)).tocsc()
    L=splu(K)
    S=np.array([idx[2*j,2*k-1] for j in range(1,2*k-1)])
    rhs=np.zeros((n,4))
    rhs[S,:2]=W=weights(k)
    rhs[S[k//2-1],2]=1.
    rhs[S[k-1],3]=1.
    X=L.solve(rhs)
    assert abs(K@X-rhs).max()<1e-12
    R=X[S]/(math.pi*math.sqrt(3))
    A=W.T@R[:,:2]
    assert abs(A[0,1])+abs(A[1,0])<2e-13
    return [k,A[0,0],A[1,1],3*A[0,0]**2,3*A[1,1]**2,R[k+k//2-2,2],R[k-1,3]]
if __name__=='__main__':
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('k var0 var1 fourth0 fourth1 common center_unrenormalized'.split())
    for k in SIZES:out.writerow(solve(k))
