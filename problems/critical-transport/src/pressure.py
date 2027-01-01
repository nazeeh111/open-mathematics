"""Measure the full central-loop generating function in one pair of half-box tensors.
Reference-free contraction. See pressure_score.py for validation and diagnostics.
"""
from mps import gate,split
from height import sweep as real_sweep
import sys,math,time,json
import numpy as np

def half(k,n,cap):
    if n==2:return real_sweep(k,cap)
    m=2*k
    state=[np.array([[[0j],[1.],[0j]]]) for _ in range(m)]
    cuts=[np.array([0]) for _ in range(m+1)]
    losses=[];logbase=0.
    t=math.acos(n/2)
    x=1/math.sqrt(2+math.sqrt(2-n))
    edge=np.array([x*np.exp(-1j*t/6),1.,x*np.exp(1j*t/6)])[None,:,None]
    for y in range(m):
        rev=bool(y%2)
        if rev:state[-1]*=edge
        for p in (range(m-2,-1,-1) if rev else range(m-1)):
            U=gate(n,True,True,rev,rev and p==0)
            state[p],state[p+1],cuts[p+1],loss=split(state[p],state[p+1],U,cuts[p],cuts[p+2],cap,rev)
            losses.append(loss)
        if not rev:state[-1]*=edge
        center=state[0 if rev else -1]
        c=np.linalg.norm(center)
        logbase+=math.log(c)
        center/=c
    return state,cuts,logbase,max(losses),np.linalg.norm(losses)
def contract(k,n,cap):
    t=time.perf_counter()
    state,cuts,z,loss,rss=half(k,n,cap)
    M=np.ones((1,1));N=M.copy()
    for A in state[:k+1]:
        M=sum(X.T@M@X for X in A.transpose(1,0,2))
    for A in state[:k:-1]:
        N=sum(X@N@X.T for X in A.transpose(1,0,2))
    # Reflection and orientation reversal preserve each turn. No complex conjugation.
    Q=cuts[k+1]
    d=np.diag(M@N)
    assert np.isfinite(d).all()
    y=[]
    for s in sorted(set(Q)):
        v=complex(d[Q==s].sum())
        y.append([int(s),v.real,v.imag])
    return dict(k=k,n=n,cap=cap,sectors=y,log_base=2*z,drop=float(loss),rss=float(rss),seconds=time.perf_counter()-t)
if __name__=='__main__':
    for line in sys.stdin:
        if not line.strip() or line.startswith('#'):continue
        kk,nn,cc=line.split()
        for k in map(int,kk.split(',')):
            for n in map(float,nn.split(',')):
                for cap in map(int,cc.split(',')):
                    print(json.dumps(contract(k,n,cap),separators=(',',':')),flush=True)
