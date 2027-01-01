"""Enclose the infinite horizontal strip by all-positive integer spin transfer.
This program uses the model specification directly. No Kac--Ward formula, walk,
interpolation, determinant predictions, or floating-point input for the magnet.
"""
from fractions import Fraction as F
from math import isqrt
import sys,csv
Z=1<<168
L=20
def physical():
    u,d,w=zip((8,0,9),(5,6,3),(7,4,10),(3,9,4),(8,11,2),(6,5,9))
    D=[F(t+2*b,a) for a,t,b in zip(u,d,w)]
    V=[F(t,t+2*b) for t,b in zip(d[1:],w[1:])]
    yield 'original',D,V
    yield 'shuffle',[D[i] for i in (3,0,5,1,4,2)],[V[i] for i in (2,3,1,4,0)]
    yield 'weak',D,[V[0],V[1],V[2]/4,V[3],V[4]]
    yield 'insert',D[:3]+[D[3]]+D[3:],V[:3]+[V[1]]+V[3:]
def down(x):return x.numerator//x.denominator
def up(x):return -down(-x)
def root(x):return isqrt(down(Z*Z*x))
def hweight(a):
    b=root(a+1)-root(a)
    return b-1,b+1
def vweight(b):
    q=root(b);assert 0<q<Z-1
    return isqrt(Z*Z*(Z-q-1)//(Z+q+1)),isqrt(Z*Z*(Z-q)//(Z+q))+1
def mult(a,b):
    return a[0]*b[0]//Z,(a[1]*b[1]+Z-1)//Z
def factors(integers):
    v=[(Z,Z)]
    for q in integers:v.extend([mult(t,q) for t in v])
    return v
def full(D,V):
    h=len(D);n=1<<h
    H=factors(list(map(hweight,D)))
    W=factors(list(map(vweight,V)))
    mask=(n>>1)-1
    even=[W[(i^(i>>1))&mask&0xaaaa] for i in range(n)]
    odd=[W[(i^(i>>1))&mask&0x5555] for i in range(n)]
    # The row index is the configuration at an even horizontal coordinate.
    A=[];B=[]
    for i in range(n):
        a,b=zip(*(mult(H[i^j],mult(even[i],odd[j])) for j in range(n)))
        assert min(a)>0 and max(b)<=Z
        A.append(a);B.append(b)
    return A,B
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def mv(A,v):return [dot(row,v) for row in A]
def tr(A):return list(zip(*A))
def perron(A,B):
    T=tr(A);S=tr(B)
    low=min(map(min,A));high=max(map(max,B))
    c=F(low,high)**2
    x=[Z]*len(A)
    for j in range(1,801):
        u=mv(A,mv(T,x))
        if j%10==0:
            w=mv(B,mv(S,x))
            r=min(F(t,s) for t,s in zip(u,x))
            R=max(F(t,s) for t,s in zip(w,x))
            gap=(R/r-1)/c
            if gap<F(1,10**26):break
        m=max(u);x=[Z*t//m for t in u]
        assert min(x)>0
    else:raise RuntimeError('no comparison vector')
    # An upper bound for every ratio B_ij / A_ij.
    error=max(max(b-a for a,b in zip(u,v)) for u,v in zip(A,B))
    inf=1+F(error,low)
    d=inf**L/(1-gap)**2-1
    assert 0<d<F(1,10**24)
    print('states',len(x),'iterations',j,'moment error <',up(d*10**32),'times 1e-32',file=sys.stderr)
    return x,d
def sign(x,k):return [v if i&(1<<k) else -v for i,v in enumerate(x)]
def solve(D,V):
    h=len(D);A,B=full(D,V)
    p,delta=perron(A,B)
    # The two ends of this block are even columns. Every site of interest
    # lies in it. All products below are exact integers, without rescaling.
    assert L%2==0
    U=[A,tr(A)]
    back={L:p}
    for i in range(L-1,-1,-1):back[i]=mv(U[i%2],back[i+1])
    den=dot(p,back[0])
    bottom=sign(p,0)
    pair=bottom
    base=p
    for t in range(18):
        if t==2:pair=sign(pair,0)
        if (t-h)%2==0:
            # For early offsets one or both later marks on the bottom are
            # still to be inserted. Keep the entire column state.
            side=sign(back[t+2],h-1)
            side=mv(U[(t+1)%2],side)
            side=sign(mv(U[t%2],side),h-1)
            x=F(dot(bottom,sign(back[t],h-1)),den)
            y=F(dot(base,side),den)
            m=max(t+2,2)
            def early(top):
                a=back[m]
                for k in range(m,-1,-1):
                    if k in (0,2):a=sign(a,0)
                    if top and k in (t,t+2):a=sign(a,h-1)
                    if k:a=mv(U[(k-1)%2],a)
                return F(dot(p,a),den)
            a=early(False) if t<2 else F(dot(pair,back[t]),den)
            z=early(True) if t<2 else F(dot(pair,side),den)
            assert 0<a<1 and 0<x<1 and 0<y<1 and 0<z<1
            yield t,(x,delta),(z-a*y,3*delta)
        base=mv(U[(t+1)%2],base)
        bottom=mv(U[(t+1)%2],bottom)
        pair=mv(U[(t+1)%2],pair)
def decimal(k):
    assert k>=0
    return str(k//(10**21))+'.'+str(k%10**21).zfill(21)
def show(a,b):
    return [decimal(down((a-b)*10**21)),decimal(up((a+b)*10**21))]
def main():
    if not __debug__:raise RuntimeError('need assertions')
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('case rows offset spin_lo spin_hi connected_lo connected_hi'.split())
    for name,D,V in physical():
        for t,spin,connected in solve(D,V):
            out.writerow([name,len(D),t,*show(*spin),*show(*connected)])
        sys.stdout.flush()
if __name__=='__main__':main()
