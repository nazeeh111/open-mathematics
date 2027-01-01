"""Direct positive sum with an exterior arc joining the two marked sources.
The two remaining ends are summed on prescribed sides. No strip polynomials,
spins or walks are used. This is a floating point check by domain enlargement.
"""
from functools import lru_cache
from collections import defaultdict
from angle_direct import gate,tiles,shift,vacant,source
import numpy as np
from scipy.sparse import csr_matrix
import csv,sys

def build(n):
    a=tiles(60)
    empty=(vacant,)*n
    @lru_cache(None)
    def step(w,mode):
        # In column 0 assign an extra slot (the outside bond), and pair
        # the bottom input to it. In column 1 reuse that slot as the input.
        if mode=='first':z=(1,0)+shift(w,2)
        elif mode=='second':z=w
        elif mode=='marked':z=(source,)+shift(w,1)
        else:z=(vacant,)+shift(w,1)
        v={z:1.}
        start=int(mode=='first')
        for j in range(start,n+start):
            r=defaultdict(float)
            for u,p in v.items():
                if u[j]==u[j+1]==source:
                    # The two free ends have just become connected.
                    # Any remaining strand must eventually make a loop.
                    if all(x==vacant for x in u[:j]+u[j+2:]):
                        r[(vacant,)*len(u)]+=p*a[0]
                else:
                    for t,f in gate(u,j,a):
                        if f:r[t]+=p*f
            v=r
        out=defaultdict(float)
        for u,p in v.items():
            j=u[-1]
            if j==vacant:out[(u[:-1],0)]+=p
            elif j==source:
                if all(x==vacant for x in u[:-1]):out[(u[:-1],1)]+=p
            else:
                t=list(u[:-1]);t[j]=source
                out[(tuple(t),1)]+=p
        return tuple((w,j,p) for (w,j),p in out.items())
    def column(state,mode,B,T):
        w,b,t=state
        modes=['blank','marked'] if mode=='left' and b<B else [mode]
        for tag in modes:
            i=int(tag=='marked')
            if b+i>B:continue
            for u,j,p in step(w,tag):
                if t+j<=T:yield (u,b+i,t+j),p
    def closure(states,mode,B,T):
        # Discover all states reachable in the homogeneous side segment.
        ix={s:i for i,s in enumerate(states)}
        row=[];col=[];val=[]
        for i,s in enumerate(states):
            for z,p in column(s,mode,B,T):
                if z not in ix:ix[z]=len(ix);states.append(z)
                row.append(ix[z]);col.append(i);val.append(p)
        M=csr_matrix((val,(row,col)),shape=(len(ix),len(ix)))
        return M,ix
    def run(B,T,lengths):
        states=[(empty,0,0)]
        U,pos=closure(states,'left',B,T)
        mid=defaultdict(float)
        for i,s in enumerate(states):
            if s[1]!=B:continue
            for z,v in column(s,'first',B,T):
                for r,u in column(z,'second',B,T):
                    mid[i,r]+=u*v
        after=list(dict.fromkeys(r for i,r in mid))
        V,at=closure(after,'blank',B,T)
        seen=at[(empty,B,T)]
        pairs=np.array([(at[r],i) for (i,r) in mid],dtype=np.int64)
        W=csr_matrix((list(mid.values()),pairs.T),shape=(len(at),len(pos)))
        x=np.zeros(len(pos));x[0]=1.
        res=[];start=0
        for l in lengths:
            for _ in range(l-start):x=U@x
            y=W@x
            for _ in range(l):y=V@y
            res.append(float(y[seen]));start=l
        return res
    return run

def main():
    if not __debug__:raise RuntimeError('assertions needed')
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(['height','side_columns','A','L','A_change','L_change'])
    for n in list(map(int,sys.argv[1:])) or range(1,9):
        run=build(n)
        m=10*(n+1)
        a=run(1,1,[m,2*m,4*m]);b=run(0,2,[m,2*m,4*m])
        assert min(a+b)>0
        w.writerow([n,4*m,a[-1],b[-1],abs(a[-1]-a[-2]),abs(b[-1]-b[-2])])
        sys.stdout.flush()
if __name__=='__main__':main()
