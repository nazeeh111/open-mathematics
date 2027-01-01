import csv,sys,math
from collections import defaultdict
import numpy as np
from angles import read,flux,kernel,h
from projection import lattice
def groups(path):
    G=defaultdict(dict)
    for r in csv.DictReader(open(path)):
        key=int(r['m']),float(r['n']),int(r['cap'])
        pair=r['type'],int(r['t'])
        assert pair not in G[key]
        G[key][pair]=complex(float(r['real']),float(r['imaginary']))
    return G
def main(paths):
    exact=read()
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('m n cap vacuum phase_abs phase_rel flux linear quadratic cubic pole shape_rms shape_max ratio_farthest exact_abs exact_rel'.split())
    for path in paths:
        for (m,n,cap),v in groups(path).items():
            assert len(v)==2*m+1
            V=v['vacuum',-1]
            X=np.array([[v[side,j] for j in range(m)] for side in ('base','left')])/V
            B,L=X.real
            cc=m//2
            graph=lattice('tri',m)
            g,z,mark,t,theta=graph
            s=cc;b=m+cc
            occ=np.concatenate([B,L,L[::-1]])
            p=z[mark]-1j*math.sqrt(3)*t/6
            M=np.dot(abs(p-p[s]),occ)
            turns=theta-theta[s]-math.pi+2*math.pi*(np.arange(len(mark))<s)
            w=np.exp(1j*(1-h(n))*turns)
            zz=z[mark]-z[mark[s]];u=z[mark]-z[mark[b]]
            pole=np.zeros(len(mark),complex);mask=u!=0
            pole[mask]=t[b]/u[mask]
            pole[~mask]=-1j*math.pi
            pole-=pole[s]
            tests=[abs(np.dot(w*occ,zz**j))/(M*m**(j-1)) for j in (1,2,3)]
            singular=float((np.dot(w*occ,pole)/w[b]).imag*m*m/M)
            i=(np.arange(m)+.5)/m
            pick=(i>=.2)&(i<=.8)
            K=kernel(m,0)[1,cc,:]
            shape=np.log((L[pick]/L[cc])/(K[pick]/K[cc])**h(n))
            emax=erel=''
            if (m,n) in exact:
                ref=exact[m,n][:,cc,:]
                emax=np.max(abs(X-ref))
                erel=np.max(abs((X-ref)[ref!=0]/ref[ref!=0]))
                if m<=7:assert erel<1e-10,(m,n,emax,erel)
            nz=X.real!=0.
            out.writerow([m,n,cap,V.real,max(abs(X.imag.flatten())),max(abs(X.imag[nz]/X.real[nz])),abs(w@occ-1),*tests,singular,np.mean(shape**2)**.5,max(abs(shape)),L[-1]/L[cc],emax,erel])
if __name__=='__main__':main(sys.argv[1:])
