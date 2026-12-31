"""Proposed boundary exponents and shapes. Uses only killed triangular Green functions."""
import csv,math,sys
from nesting_predict import geometry
from scipy.sparse import coo_matrix,eye
from scipy.sparse.linalg import splu
import numpy as np
ns=(0.,.5,1.,1.5,2.)
def green(k):
    g=geometry(k,'full')
    faces=[(x,y) for x,y in g if (x+y)%2 and all((x+i,y+j) in g for i in (-1,0,1) for j in (0,1))]
    idx={v:i for i,v in enumerate(faces)}
    n=len(idx)
    a,b=zip(*((i,idx[x+u,y+v]) for (x,y),i in idx.items()
              for u,v in ((2,0),(-2,0),(1,1),(1,-1),(-1,-1),(-1,1)) if (x+u,y+v) in idx))
    mat=eye(n,format='csc')-coo_matrix((np.full(len(a),1/6),(a,b)),shape=(n,n)).tocsc()
    indices=[idx[2*j,2*k-1] for j in range(1,2*k-1)]
    rhs=np.zeros(n);rhs[indices[0]]=1.
    sol=splu(mat).solve(rhs)
    assert abs(mat@sol-rhs).max()<1e-11 and sol.min()>0
    return sol[indices]
def main(sizes):
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('k n j beta doubling far_doubling green abs_two profile'.split())
    for k in sizes:
        G=green(k)
        for n in ns:
            beta=1+2*math.acos(n/2)/math.pi
            z=G**beta
            mean=(z[k-2]+z[k-1])*.5
            for j,g in enumerate(G):
                out.writerow([k,n,j+1,beta,2**(-beta),2**(-2*beta),g,g/(2*math.pi*math.sqrt(3)) if n==2 else '',z[j]/mean])
if __name__=='__main__':main(tuple(map(int,sys.argv[1:])) or (4,6,8,12,16,24,32))
