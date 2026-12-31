"""Three-state oriented tensor network. The only approximation is a local singular
value cut plus floating point. Its errors are not probability confidence intervals."""
import itertools,csv,sys,math,time
import numpy as np
from functools import lru_cache
from scipy.linalg import svd
from geometry import layout,CASES
signs=np.array([-1,0,1])
@lru_cache(None)
def gate(n,live1,live2,mirror,finish):
    x=1/math.sqrt(2+math.sqrt(2-n))
    angle=math.acos(n/2)
    def site(flux,axes,alive):
        if not any(flux):return 1.
        if not alive or sorted(flux)!=[-1,0,1]:return 0.
        turn=(axes[flux.index(1)]-axes[flux.index(-1)])%12-6
        assert abs(turn)==2
        return x*np.exp(1j*angle*turn/12)
    G=np.zeros((3,3,3,3),dtype=complex)
    for a,b,c,d in itertools.product((-1,0,1),repeat=4):
        if a+b!=c+d:continue
        h=a-c
        if abs(h)>1:continue
        U=site([-a,c,h],[-5,3,-1],live1)
        D=site([-h,-b,d],[5,-3,1],live2)
        G[c+1,d+1,a+1,b+1]=U*D
    if mirror:G=G.conj().transpose(1,0,3,2).copy()
    if finish:G[[0,2],:,:,:]=0.
    return G.reshape(9,9)

def split(A,B,U,ql,qr,cap,back):
    l,m=A.shape[0],A.shape[2];r=B.shape[2]
    # Two-site tensor with the conserved charge as a block index.
    t=A.reshape(l*3,m)@B.reshape(m,3*r)
    Y=U@t.reshape(l,9,r).transpose(1,0,2).reshape(9,l*r)
    t=Y.reshape(3,3,l,r).transpose(2,0,1,3).reshape(l*3,3*r)
    i=(ql[:,None]+signs[None,:]).ravel()
    j=(qr[None,:]-signs[:,None]).ravel()
    blocks=[];values=[]
    for q in range(max(i.min(),j.min()),min(i.max(),j.max())+1):
        rows=np.flatnonzero(i==q);cols=np.flatnonzero(j==q)
        if not len(rows)*len(cols):continue
        z=t[rows[:,None],cols]
        if not z.any():continue
        u,s,v=svd(z,full_matrices=False,check_finite=False,lapack_driver='gesdd')
        blocks.append((q,rows,cols,u,s,v))
        values.extend(s)
    if not values: raise ValueError("no live sectors")
    values=np.sort(values)[::-1]
    rank=min(cap,int(np.sum(values>values[0]*2.e-15)))
    level=values[rank-1]
    lost=float(np.linalg.norm(values[rank:])/np.linalg.norm(values))
    X=np.zeros((l*3,rank),complex)
    Y=np.zeros((rank,3*r),complex)
    Q=np.empty(rank,dtype=int)
    remaining_equal=rank-int(np.sum(values>level))
    used=0
    for q,rows,cols,u,s,v in blocks:
        k=int(np.sum(s>level))
        extra=min(remaining_equal,int(np.sum(s==level)))
        remaining_equal-=extra
        k+=extra
        if k:
            ix=slice(used,used+k)
            X[rows,ix]=u[:,:k]*(s[:k] if back else 1.)
            Y[ix,cols]=v[:k,:]*(1. if back else s[:k,None])
            Q[ix]=q
            used+=k
    assert used==rank
    return X.reshape(l,3,rank),Y.reshape(rank,3,r),Q,lost

def contract(k,case,n,active,cap):
    W,H,a,b,rows=layout(k,case)
    m=(W+1)//2
    x=1/math.sqrt(2+math.sqrt(2-n));phase=math.acos(n/2)
    def init():
        v=[np.zeros((1,3,1),complex) for _ in range(m)]
        for j in range(m):v[j][0,1+int(active and j==k),0]=1
        return v
    psi=init()
    cuts=[np.array([int(active and j>k)]) for j in range(m+1)]
    history=[]
    end=np.array([x*np.exp(-1j*phase/6),1.,x*np.exp(1j*phase/6)])[None,:,None]
    for y,(l,r) in enumerate(rows):
        back=bool(y%2)
        edge=end if l<=W-1<r else np.array([0.,1.,0.])[None,:,None]
        if back:psi[-1]*=edge
        for p in (range(m-2,-1,-1) if back else range(m-1)):
            i=2*p+int(back);j=2*p+int(not back)
            U=gate(n,l<=i<r,l<=j<r,back,back and p==0)
            psi[p],psi[p+1],cuts[p+1],lost=split(psi[p],psi[p+1],U,cuts[p],cuts[p+2],cap,back)
            history.append(lost)
        if not back:psi[-1]*=edge
    f=np.ones(1,complex)
    for j in range(m):f=f@psi[j][:,1+int(active and j==k),:]
    result=f.item()/(x if active else 1.)
    return result,max(history),math.sqrt(sum(l*l for l in history))
def main():
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('k case n source chi real imag max_drop rss_drop seconds'.split())
    for line in sys.stdin:
        if not line.strip() or line.startswith('#'):continue
        ks,cases,ns,ss,chis=line.split()
        for k,case,n,s,chi in itertools.product(map(int,ks.split(',')),CASES if cases=='*' else cases.split(','),map(float,ns.split(',')),map(int,ss.split(',')),map(int,chis.split(','))):
            start=time.perf_counter()
            z,drop,rss=contract(k,case,n,s,chi)
            out.writerow([k,case,n,s,chi,z.real,z.imag,drop,rss,time.perf_counter()-start]);sys.stdout.flush()
if __name__=='__main__': main()
