"""Predict two topological observables from killed walks and free Ising, before adding path data."""
from word_layout import geometry,rows,invert
from side_layout import targets,sizes,shifts
import csv,math,sys,hashlib
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix,eye
from scipy.sparse.linalg import splu
from scipy.special import hyp2f1
def solve(k,mask):
    geom,a,b=geometry(k,0,mask)
    limits=rows(k,mask)
    faces=[(x,y) for x,y in geom if (x+y)%2 and all((x+i,y+j) in geom for i in (-1,0,1) for j in (0,1))]
    assert len(faces)==sum(map(len,geom.values()))//2-len(geom)+1
    idx={z:i for i,z in enumerate(faces)}
    n=len(idx)
    def outside(x,y,j):
        if y==-1 or y==4*k-1:
            col=a[0] if y<0 else b[0]+2*j
            assert x!=col
            return int(x>col)
        left=x-1<max(limits[y][0],limits[y+1][0])
        right=x+1>=min(limits[y][1],limits[y+1][1])
        assert left!=right,(x,y,left,right)
        return int(right)
    pairs=targets(k)
    rhs=np.zeros((n,len(shifts)+len(pairs)))
    starts=[];ends=[]
    for (x,y),i in idx.items():
        for u,v in ((2,0),(-2,0),(1,1),(1,-1),(-1,-1),(-1,1)):
            p=(x+u,y+v)
            if p in idx:starts.append(i);ends.append(idx[p])
            else:
                for c,j in enumerate(shifts):rhs[i,c]+=outside(*p,j)/6
    zz=lambda pos:idx[2*pos,2*k-1]
    for c,(_,l,h) in enumerate(pairs,len(shifts)):rhs[zz(l),c]=1.
    M=eye(n,format='csc')-coo_matrix((np.full(len(ends),1/6),(starts,ends)),shape=(n,n)).tocsc()
    sol=splu(M).solve(rhs)
    assert abs(M@sol-rhs).max()<1e-12
    for c,(s,l,h) in enumerate(pairs,len(shifts)):
        v=sol[zz(h),c]
        assert v>=-1e-13
        sig=math.exp(-2*math.pi*v/math.sqrt(3))
        rho=1-sig*hyp2f1(1.,4/3,5/3,1-sig)
        for e,j in enumerate(shifts):
            u,w=sol[zz(l),e],sol[zz(h),e]
            assert -1e-13<u<1+1.e-13 and -1e-13<w<1+1.e-13
            p,q=(math.sin(z*math.pi/2)**2 for z in [u,w])
            both=p*q+rho*math.sqrt(p*q*(1-p)*(1-q))
            yield (j,s),[u,w,v,sig,rho,p,q,both]
def law(p,q,b):
    return [1-p-q+b,p-b,q-b,b]
def main():
    for row in Path('results/words.sha256').read_text().splitlines():
        sig,file=row.split(None,1)
        assert hashlib.sha256(Path(file).read_bytes()).hexdigest()==sig
    data={(int(r['k']),int(r['shift']),int(r['mask'])):float(r['avoid_joint']) for r in csv.DictReader(open('results/word_forecasts.csv'))}
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('k shift pair mask u v green sigma rho p q both avoid joint0 joint1 joint2 joint3 separate0 separate1 separate2 separate3'.split())
    for k in sizes[1:]:
        G=[dict(solve(k,i)) for i in range(256)]
        for j,s in G[0]:
            Z=[data[k,j,i] for i in range(256)]
            V=[g[j,s] for g in G]
            Q=[]
            for sep in [False,True]:
                T=[law(p,q,p*q if sep else b) for *_,p,q,b in V]
                Q.extend(invert([z*r[h] for r,z in zip(T,Z)]) for h in range(4))
            for i in range(256):
                out.writerow([k,j,s,i,*V[i],Z[i],*[q[i] for q in Q]])
        print('side forecasts',k,file=sys.stderr,flush=True)
if __name__=='__main__':main()
