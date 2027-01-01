"""Expose all boundary targets for a central source by two sweeps of a triangle.
No polymer forecasts are used. Source-free legs are read as two opposite charges.
"""
import csv,sys,math,time
import numpy as np
from mps import gate,split

def triangle(M,n,cap,source):
    assert M%2 and M>=3
    insert=M//2
    x=1/math.sqrt(2+math.sqrt(2-n)); angle=math.acos(n/2)
    state=[];cuts=[np.array([0],dtype=int)];losses=[]
    for y in range(M):
        incoming=int(source and y==insert)
        back=bool((y-insert)%2)
        assert not(incoming and back)
        fresh=np.zeros((1,3,1),complex)
        fresh[0,1+incoming,0]=1.
        if back:
            state.append(fresh);cuts.append(cuts[-1].copy())
        else:
            state.insert(0,fresh)
            if incoming:cuts=[v+1 for v in cuts]
            cuts.insert(0,np.array([0],dtype=int))
        # Two oriented local vertices at a time. The cut grows by one at each step.
        U=gate(n,True,True,back,False)
        for p in (range(y-1,-1,-1) if back else range(y)):
            state[p],state[p+1],cuts[p+1],loss=split(state[p],state[p+1],U,cuts[p],cuts[p+2],cap,back)
            losses.append(loss)
        phi=angle/6*(-1 if back else 1)
        state[0 if back else -1]*=np.array([x*np.exp(-1j*phi),1,x*np.exp(1j*phi)])[None,:,None]
    # All outward signs at the base are positive flux. For a base source the
    # negative sign is used. Dividing by the exterior phases should give a real number.
    center=M//2
    def coeff(target=None):
        seq=np.ones(1,complex)
        for j in range(M):
            pos=1+int(j==target)-int(not source and j==center and target is not None)
            seq=seq@state[j][:,pos,:]
        return seq.item()
    if not source:
        V=coeff()
        # Leftward outgoing at the base has a negative total turn in sweep coordinates.
        line=[0j if t==center else coeff(t)*np.exp(1j*angle*(-1 if t>center else 1)/2) for t in range(M)]
    else:
        V=None
        # Left side to base in sweep coordinates has total turn +pi/3.
        line=[coeff(t)*np.exp(-1j*angle/6) for t in range(M)]
    return V,np.array(line),max(losses),math.sqrt(sum(l*l for l in losses))
def main():
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('m n cap type t real imaginary maxloss rss seconds'.split())
    for line in sys.stdin:
        if not line.strip() or line[0]=='#':continue
        a,b,c=line.split()
        for M in map(int,a.split(',')):
            for n in map(float,b.split(',')):
                for cap in map(int,c.split(',')):
                    for source in (0,1):
                        start=time.perf_counter()
                        V,A,mx,rss=triangle(M,n,cap,source)
                        elapsed=time.perf_counter()-start
                        if not source:out.writerow([M,n,cap,'vacuum',-1,V.real,V.imag,mx,rss,elapsed])
                        for j,v in enumerate(A):out.writerow([M,n,cap,'left' if source else 'base',j,v.real,v.imag,mx,rss,elapsed])
                        sys.stdout.flush()
if __name__=='__main__': main()
