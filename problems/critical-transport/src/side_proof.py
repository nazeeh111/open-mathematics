"""Integer certificate of a two-obstacle failure for a continuum of blends.

NumPy object arrays contain ordinary exact Python integers. Floating-point sparse
solves propose vectors only. Integer residuals and comparison functions prove the
walk bounds. All transcendental functions below use rational enclosures.
"""
from fractions import Fraction as F
import sys,json
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import splu
from word_layout import geometry,rows
from word_exact import ising

from intervals import D,Box,box,pi,cos,exponential,response,floor,ceil

def spins(k,mask,shifts):
    # Give the whole pair weight to the even color. A used black site costs
    # 1 after clearing its denominator, an empty black site costs 3.
    m=2*k;N=1<<m
    v=np.zeros(N,dtype=object)
    v[0]=v[1<<k]=1
    for y,(l,r) in enumerate(rows(k,mask)):
        if y%2 and not l<=0<r:v[1::2]=0  # unmatched white site
        for p in range(m-1):
            x=2*p+y%2
            u=v.reshape((-1,4,1<<p));w=np.zeros_like(u)
            first=l<=x<r;second=l<=x+1<r
            w[:,0,:]=3*u[:,0,:]
            if first:w[:,1,:]=u[:,1,:]
            if second:w[:,2,:]=3*u[:,2,:]
            if first and second:
                w[:,3,:]=u[:,3,:]
                w+=u[:,::-1,:]  # horizontal edge uses both vertices
            v=w.reshape(N)
        if y%2:
            w=np.zeros_like(v);w[::2]=v[:N//2];v=w
        else:
            v[:N//2]*=3
            if not l<=4*k-2<r:v[N//2:]=0
    assert type(v[0]) is int
    return [F(v[1<<(k+j)],v[0]) for j in shifts]
def linear(points,near,d,rhs,values,W):
    ids={v:i for i,v in enumerate(points)}
    adj=[[ids[y] for y in near(v) if y in ids] for v in points]
    a,b,w=zip(*([(i,i,d) for i in range(len(adj))]+[(i,j,-1) for i,row in enumerate(adj) for j in row]))
    M=coo_matrix((w,(a,b)),shape=(len(adj),)*2).tocsc()
    lu=splu(M)
    # (...-x)(x+2) is nonnegative on every missing-neighbor site.
    barrier=[(W+1-x)*(x+2) for x,y in points]
    def apply(u):return [d*u[i]-sum(u[j] for j in neigh) for i,neigh in enumerate(adj)]
    assert min(apply(barrier))>=1
    out=[]
    for target in rhs:
        u=[0]*len(adj);den=1<<88
        for rep in range(2):
            err=[den*x-y for x,y in zip(target,apply(u),strict=True)]
            proposal=lu.solve(np.array(err,dtype=float))
            u=[y+round(float(z)) for y,z in zip(u,proposal,strict=True)]
        E=max(abs(den*x-y) for x,y in zip(target,apply(u),strict=True))
        out.append([Box(floor(F((u[i]-barrier[i]*E)*D,den)),ceil(F((u[i]+barrier[i]*E)*D,den))) for i in map(ids.get,values)])
    return out
def fields(k,m,shifts):
    g,a,_=geometry(k,0,m);cuts=rows(k,m);W=4*k-1
    values=[(2*k-1+2*j,4*k-1) for j in shifts]
    W0,=linear(list(g),g.get,3,[[3*int(p==a) for p in g]],values,W)
    faces=[(x,y) for x,y in g if (x+y)%2 and all((x+i,y+j) in g for i in [-1,0,1] for j in [0,1])]
    cells=set(faces)
    def neighbors(v):
        x,y=v
        return [(x+dx,y+dy) for dx,dy in [(2,0),(-2,0),(1,1),(1,-1),(-1,1),(-1,-1)]]
    def exit_right(v,j):
        x,y=v
        if y<0:return int(x>a[0])
        if y>=W:return int(x>a[0]+2*j)
        lo=max(cuts[y][0],cuts[y+1][0]);hi=min(cuts[y][1],cuts[y+1][1])
        assert (x<=lo)!=(x>=hi-1)
        return int(x>=hi-1)
    probes=[(2*h,2*k-1) for h in [2*k//3,2*k-1-2*k//3]]
    rhs=[[6*int(v==probes[0]) for v in faces]]
    rhs.extend([sum(exit_right(y,j) for y in neighbors(v) if y not in cells) for v in faces] for j in shifts)
    G,*angles=linear(faces,neighbors,6,rhs,probes,W)
    sig=exponential(2*pi*G[1]/box(3).root());rho=response(sig)
    both=[]
    for u,v in angles:
        p=(1-cos(pi*u))/2;q=(1-cos(pi*v))/2
        both.append(p*q+rho*(p*q*(1-p)*(1-q)).root())
    return W0,both
def main():
    if not __debug__:raise ValueError('Requires Python assertions')
    shifts=[-1,0]
    for m in [0,8,32,40]:
        for j,q in zip(shifts,spins(2,m,shifts)):
            # The old expansion records the odd t from the path edges separately.
            assert 3*q==ising(*geometry(2,j,m))
    evidence={}
    for m in [0,8,32,40]:
        mag=spins(8,m,shifts)
        greens,both=fields(8,m,shifts)
        if not m:refM,refW=mag,greens
        for n,j in enumerate(shifts):
            I=box(mag[n]/refM[n]);W=greens[n]/refW[n]
            M=(I**5).root(4);P=(W**5).root(8)
            mix=(I**3*W).root(4)
            evidence[j,m]=M,P,mix,both[n]
        print('integer parity and both Green equations',m,file=sys.stderr,flush=True)
    table={f'{j},{m}':{k:x.data() for k,x in zip(['magnet','walk','mix','both'],a)} for (j,m),a in evidence.items()}
    def weight(j,m,n):return evidence[j,m][n]*evidence[j,m][3]
    def delta(j,n):return weight(j,0,n)+weight(j,40,n)-weight(j,8,n)-weight(j,32,n)
    centered=delta(0,2)
    assert -20571*D//10**7 < centered.l <= centered.h < -20570*D//10**7
    # For the positive coefficient at 40, take the convex chord. For 8 and
    # 32 use the tangent and log(P/M) >= 1-M/P. Endpoints bound this line.
    head=delta(-1,0)
    tail=weight(-1,0,0)+weight(-1,40,1)
    for m in (8,32):
        M,P,_,b=evidence[-1,m]
        tail=tail-b*M*(2-M/P)
    assert max(head.h,tail.h)<-D//4000
    obj=dict(den=D,rows=table,center_mixed=centered.data(),shifted_affine_upper_endpoints=[head.data(),tail.data()])
    print(json.dumps(obj,indent=2))
if __name__=='__main__':main()
