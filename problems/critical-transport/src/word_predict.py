"""Forecast a whole distribution from two sparse resolvents. Never read path data."""
import math,sys,csv,subprocess
import numpy as np
from scipy.sparse import eye,coo_matrix
from scipy.sparse.linalg import splu
from word_layout import sizes,shifts,geometry,request,invert,avoid

def solve(k,mask):
    g,a,b=geometry(k,0,mask)
    ends=[(b[0]+2*j,b[1]) for j in shifts]
    idx={v:i for i,v in enumerate(g)}
    edges=[(v,u) for v in g for u in g[v]]
    rows,cols=zip(*((idx[v],idx[u]) for v,u in edges))
    mat=3*eye(len(g),format='csc')-coo_matrix((np.ones(len(edges)),(rows,cols)),shape=(len(g),)*2).tocsc()
    r=np.zeros(len(g));r[idx[a]]=3.
    value=splu(mat).solve(r)
    assert max(abs(mat@value-r))<2e-12
    green=value[[idx[c] for c in ends]]
    index={e:i for i,e in enumerate(edges)}
    pos={v:complex(v[0]*math.sqrt(3)/2,1.5*v[1]+.25*(-1)**sum(v)) for v in g}
    def phase(e,f):
        t=f/e
        return (t/abs(t))**0.5
    t=1/math.sqrt(3.)
    I=[];J=[];D=[];rhs=np.zeros(len(edges),complex)
    # Reverse all paths to solve for one source and three probes.
    for i,(v,u) in enumerate(edges):
        d=pos[u]-pos[v]
        for w in g[u]:
            if w!=v:
                I.append(i);J.append(index[u,w]);D.append(t*phase(d,pos[w]-pos[u]))
        if u==a:rhs[i]=phase(d,-1j)
    kw=eye(len(edges),format='csc',dtype=complex)-coo_matrix((D,(I,J)),shape=(len(edges),)*2).tocsc()
    f=splu(kw).solve(rhs)
    assert max(abs(kw@f-rhs))<3e-12
    spin=np.array([sum(t*phase(-1j,pos[w]-pos[c])*f[index[c,w]] for w in g[c]) for c in ends])
    assert max(abs(spin.imag))<1e-11 and min(spin.real)>0 and min(green)>0
    return green,spin.real

def main(sizes):
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('k shift mask W I Rw R1 avoid_walk avoid_magnet avoid_joint walk magnet joint independent'.split())
    for k in sizes:
        raw=[]
        tests=[]
        for mask in range(256):
            raw.append(solve(k,mask))
            if k<=4 or mask in {0,1,22,63,85,127,128,154,170,199,243,255}:
                tests.extend((mask,j) for j in shifts)
        data=np.asarray(raw)
        ans=subprocess.check_output(['build/parity'],input=''.join(request(k,j,m)+'\n' for m,j in tests),text=True)
        err=max(abs(data[m,1,shifts.index(j)]/float(v)-1) for (m,j),v in zip(tests,ans.split(),strict=True))
        assert err<2e-11
        print(k,'magnetic checks',len(tests),'max relative difference',err,file=sys.stderr)
        for col,j in enumerate(shifts):
            W,I=data[:,:,col].T
            w,m=W/W[0],I/I[0]
            assert 0<np.min(w)<=np.max(w)<=1. and 0<np.min(m)<=np.max(m)<=1.
            Q=[w**.625,m**1.25,w**.25*m**.75]
            preds=[invert(z) for z in Q]
            for z,v in zip(Q,preds):assert max(abs(avoid(v)-z))<2e-13
            for mask in range(256):
                prod=math.prod(1-Q[2][1<<i] if mask>>i&1 else Q[2][1<<i] for i in range(8))
                out.writerow([k,j,mask,W[mask],I[mask],w[mask],m[mask],*[v[mask] for v in Q+preds],prod])
        sys.stdout.flush()
if __name__=='__main__':main(tuple(map(int,sys.argv[1:])) or sizes)
