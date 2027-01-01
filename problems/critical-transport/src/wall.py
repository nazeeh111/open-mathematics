"""Reverse block elimination normal to a flat wall. Costs O(k^4) time and O(k^2) space."""
import csv,sys,math
import numpy as np
from scipy.linalg.lapack import dpotrf,dpotri
from scipy.linalg import solve

def inverse(K):
    tri,info=dpotrf(K,lower=True,clean=False)
    assert info==0
    X,info=dpotri(tri,lower=True)
    assert info==0
    return np.tril(X)+np.tril(X,-1).T

def continuum(t,left=True):
    # Units are sqrt(3)/2 in each direction. Sums are exponentially convergent.
    w=4-t if left else 4-2*t
    x=2-t
    return sum(n*math.sin(math.pi*n*x/w)**2/math.sinh(math.pi*n*4*math.sqrt(3)/w) for n in range(1,31))/w**2
def wall(k):
    h=4*k
    t=2*k-1
    matrices=[]
    for p in range(2):
        Q=3*np.eye(h)
        j=np.arange(p,h-1,2)
        Q[j,j+1]=Q[j+1,j]=-1
        matrices.append(Q)
    C=np.zeros((h,h))
    answer=[]
    for j in range(4*k-2,-1,-1):
        if j<k:
            midway=[]
            for p in range(2):
                Y=U[p::2]
                other=solve(3*np.eye(2*k)-C[p::2,p::2],Y[:,1],assume_a='pos')
                midway.append(g+Y[:,0]@other)
        C=inverse(matrices[j%2]-C)
        if j==t:
            U=C[:,[0,-1]].copy()
            g=C[0,-1]
        elif j<t:
            V=C@U
            old=g
            g+=U[:,0]@V[:,1]
            U=V
            if j<k:
                assert g>max(midway)>=min(midway)>old>0
                answer.append([k,j,3*g,3*midway[0],3*midway[1],3*old,math.log(g/old),
                               *[math.log(r/old) for r in midway]])
    return list(reversed(answer))
def main(sizes):
    eta=1/(3+math.sqrt(3))
    ratio=continuum(1)/continuum(0)
    print('limits',eta,ratio,'polymer if restriction',ratio**.625,'two walls',(continuum(1,False)/continuum(0))**.625,file=sys.stderr)
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('k j green_before green_even_left green_odd_left green_after full_cost even_leaf_cost odd_leaf_cost'.split())
    for k in sizes:
        rows=wall(k)
        v=np.array(rows)
        r=v[-1,5]/v[0,2]
        assert abs(math.log(r)+v[:,6].sum())<1e-10
        print(k,'ratio',r,'fractions',v[:,7:].sum(0)/v[:,6].sum(),file=sys.stderr,flush=True)
        out.writerows(rows)
        sys.stdout.flush()
if __name__=='__main__':main([int(s) for s in sys.argv[1:]] or [*range(2,9),12,16,24,32,48,64,96,128])
