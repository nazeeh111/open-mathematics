"""A marked boundary edge at the center seam. No complex conjugation in gluing."""
import csv,math,sys,time,json
import numpy as np
from pressure import half
def profile(k,n,cap):
    t=time.perf_counter()
    state,cuts,base,loss,rss=half(k,n,cap)
    m=len(state)
    N=[None]*(m+1)
    N[m]=np.ones((1,1))
    for p in range(m-1,-1,-1):
        N[p]=sum(A@N[p+1]@A.T for A in state[p].transpose(1,0,2))
    den=complex(N[0][0,0])
    assert abs(den)>1e-10
    angle=math.acos(n/2)
    M=np.ones((1,1));v=[]
    for p in range(m-1):
        M=sum(A.T@M@A for A in state[p].transpose(1,0,2))
        q=cuts[p+1]
        if p==1:
            # Extra canonical sectors may remain after the final left projection.
            # Only the sectors that carry weight can contribute to the insertion.
            assert np.linalg.norm(M[abs(q)>1,:])<1e-11*max(1.,np.linalg.norm(M))
            M=M*(q*np.exp(1j*q*angle)/2)[:,None]
        if p>0:
            # Sum over both bond coordinates with a charge insertion on only one copy.
            y=np.sum(M*N[p+1]*q[:,None])/den
            v.append([float(y.real),float(y.imag)])
    assert len(v)==2*k-2
    return dict(k=k,n=n,cap=cap,values=v,logZ=2*base+math.log(abs(den)),
                phase=den.imag/abs(den),drop=float(loss),rss=float(rss),seconds=time.perf_counter()-t)
def main():
    for s in sys.stdin:
        if s.lstrip().startswith('#') or not s.strip():continue
        ks,ns,caps=s.split()
        for k in map(int,ks.split(',')):
            for n in map(float,ns.split(',')):
                for c in map(int,caps.split(',')):
                    v=profile(k,n,c)
                    print(json.dumps(v,separators=(',',':')),flush=True)
                    print(k,n,c,v['values'][k-1],v['values'][-1],round(v['seconds'],1),file=sys.stderr,flush=True)
if __name__=='__main__':main()
