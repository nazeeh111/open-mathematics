"""Two collective height modes in critical O(2), using an oriented half-plane state.
Every seam word determines the heights along the seam exactly. No sampled loops.
"""
import csv,sys,math,time
from math import sqrt
import numpy as np
from mps import gate,split
from height_predict import weights

def sweep(k,cap):
    m=2*k
    state=[np.array([[[0.],[1.],[0.]]]) for _ in range(m)]
    cuts=[np.array([0]) for _ in range(m+1)]
    losses=[];logbase=0.
    edge=np.array([1/sqrt(2),1.,1/sqrt(2)])[None,:,None]
    for y in range(m):
        rev=bool(y%2)
        if rev:state[-1]*=edge
        for p in (range(m-2,-1,-1) if rev else range(m-1)):
            U=gate(2.,True,True,rev,rev and p==0).real
            A,B,cuts[p+1],loss=split(state[p],state[p+1],U,cuts[p],cuts[p+2],cap,rev)
            state[p]=A.real.copy()
            state[p+1]=B.real.copy()
            losses.append(loss)
        if not rev:state[-1]*=edge
        center=state[0 if rev else -1]
        c=np.linalg.norm(center)
        logbase+=math.log(c)
        center/=c
    return state,cuts,logbase,max(losses),np.linalg.norm(losses)

def integrate(state,cuts):
    m=len(state);k=m//2;W=weights(k)
    # Zero, first through fourth raw moments of two observables,
    # a two-probe product and its one-point control.
    M=np.zeros((11,1,1))
    M[0]=1.
    for p,A in enumerate(state):
        M=sum(X.T@(M@X) for X in A.transpose(1,0,2))
        q=cuts[p+1].astype(float)
        if 1<=p<=m-2:
            for mode in range(2):
                z=q*W[p-1,mode]
                powers=[z,z*z,z*z*z,z*z*z*z]
                for j in range(4,0,-1):
                    for t in range(1,j+1):
                        M[mode*4+j]+=math.comb(j,t)*M[mode*4+j-t if t<j else 0]*powers[t-1]
            if p in (k//2,k+k//2-1):M[9]=(M[0] if p==k//2 else M[9])*q
            if p==k:M[10]=M[0]*q*q
    values=M[:,0,0]
    assert abs(values[0]-1)<1.e-9
    return values/values[0]

def run(k,cap):
    t=time.perf_counter()
    A,Q,z,mx,rss=sweep(k,cap)
    V=integrate(A,Q)
    assert min(V[2],V[4],V[6],V[8],V[9],V[10])>0.
    return [k,cap,V[2],V[6],V[4],V[8],V[9],V[10],2*z,max(abs(V[[1,3,5,7]])),mx,rss,time.perf_counter()-t]
def main():
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('k cap var0 var1 fourth0 fourth1 common center logZ odd max_loss rss seconds'.split())
    for line in sys.stdin:
        if not line.strip() or line.startswith('#'):continue
        ks,caps=line.split()
        for k in map(int,ks.split(',')):
            for cap in map(int,caps.split(',')):
                v=run(k,cap)
                if k<=8:
                    row=next(r for r in csv.DictReader(open('results/nesting.csv')) if int(r['k'])==k and r['case']=='full' and float(r['n'])==2.)
                    diff=[v[6]-float(row['common']),v[7]-float(row['mean']),v[8]-math.log(float(row['vacuum']))]
                    assert max(map(abs,diff))<.002,(k,cap,diff)
                out.writerow(v);sys.stdout.flush()
if __name__=='__main__':main()
