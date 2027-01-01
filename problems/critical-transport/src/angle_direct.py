"""Independent positive-configuration calculation on small rhombic strips.
Represent each cut as a tuple of mates, using -1 for vacancy and -2 for a source.
Local weights are the trigonometric tile weights. No arch polynomials are used.
Only the final geometric sums require floating-point linear algebra.
"""
from math import pi,sin,cos
from functools import lru_cache
import csv,sys,itertools
import numpy as np
vacant=-1;source=-2

@lru_cache(None)
def words(n,odd):
    if n==0:return () if odd else ((),)
    ans=[]
    for a in words(n-1,odd):ans.append((vacant,)+shift(a,1))
    if odd:
        for a in words(n-1,False):ans.append((source,)+shift(a,1))
    for j in range(1,n):
        for a,b in itertools.product(words(j-1,False),words(n-j-1,odd)):
            ans.append((j,)+shift(a,1)+(0,)+shift(b,j+1))
    return tuple(ans)
def shift(a,m):return tuple(v+m if v>=0 else v for v in a)
def flip(w):return tuple(len(w)-1-v if v>=0 else v for v in w[::-1])
def tiles(phi):
    u=phi*pi/480
    l=pi/8;d=cos(2*l)
    z=sin(2*l+u)*sin(3*l+u)
    A=d*sin(3*l-u)/z;U=d*sin(u)/z
    B=sin(u)*sin(3*l-u)/z
    E=sin(3*l-u)*sin(2*l-u)/z
    F=sin(u-l)*sin(u)/z
    assert min(A,U,B,E,F)>-1e-14 and E<=A*A+1.e-14 and F<=U*U+1.e-14
    return A,U,B,max(0,E),max(0,F)

def gate(w,j,c):
    p=j;r=j+1;a,b=w[p],w[r]
    A,U,B,E,F=c
    if a==b==vacant:
        yield w,1.
        q=list(w);q[p],q[r]=r,p;yield tuple(q),A
    elif a==vacant or b==vacant:
        yield w,U
        i,k=(r,p) if a==vacant else (p,r)
        q=list(w);m=w[i];q[k]=m;q[i]=vacant
        if m>=0:q[m]=k
        yield tuple(q),B
    else:
        if F:yield w,F
        if a==r:return
        assert a!=source or b!=source
        q=list(w)
        if a>=0:q[a]=b
        if b>=0:q[b]=a
        q[p]=q[r]=vacant
        yield tuple(q),A
        if E:
            q[p],q[r]=r,p
            yield tuple(q),E

def sweep(vec,phis,new):
    v={((source if new else vacant),)+shift(w,1):z for w,z in vec.items()}
    for j,phi in enumerate(phis):
        ans={};coeff=tiles(phi)
        for w,x in v.items():
            for z,y in gate(w,j,coeff):ans[z]=ans.get(z,0.)+x*y
        v=ans
    return v
def reduced(v):return {w[:-1]:t for w,t in v.items() if w[-1]==vacant}
def vacuum_and_source(phis):
    # First build the half-column environment with no marked point.
    h=len(phis)
    z0=words(h,False);z1=words(h,True)
    def matrix(states):
        pos={w:j for j,w in enumerate(states)}
        T=np.zeros((len(states),len(states)))
        for i,a in enumerate(states):
            for w,t in reduced(sweep({a:1.},phis,False)).items():
                T[pos[w],i]=t
        return T
    v=matrix(z0)
    assert v[0,0]==1 and np.all(v[0,1:]==0)
    v[0,0]=0.
    start=np.zeros(len(v));start[0]=1.
    prior=np.linalg.solve(np.eye(len(v))-v,start)
    assert np.min(prior)>-1.e-12 and prior[0]==1.
    env=dict(zip(z0,prior))
    e=sweep(env,phis,True)
    single=reduced(e)
    J=np.eye(len(z1))-matrix(z1)
    p=np.array([single.get(w,0.) for w in z1])
    q=np.linalg.solve(J,p)
    m=np.linalg.solve(J,q)
    assert min(q)>-1.e-12 and min(m)>-1.e-12
    assert max(abs(J@q-p))<1e-11 and max(abs(J@m-q))<1e-11
    def compact(d):return {k:v for k,v in d.items() if v}
    return compact(env),compact(e),compact(single),compact(dict(zip(z1,q))),compact(dict(zip(z1,m)))

def connectivity(a,b):
    q=a.index(source)
    visited=set()
    step=b
    while q>=0:
        if q in visited:return False
        visited.add(q)
        q=step[q];step=a if step is b else b
    return q==source and len(visited)==sum(x!=vacant for x in a)
def glue(v,w):
    lookup={}
    def mask(x):return tuple(t!=vacant for t in x)
    for b,y in w.items():lookup.setdefault(mask(b),[]).append((b,y))
    s=0.
    for a,x in v.items():
        for b,y in lookup.get(mask(a),()):
            if connectivity(a,b):s+=x*y
    return s
def mirror(s):return tuple(180-x for x in s)
def solve(s):
    cache={}
    def get(u):
        if u not in cache:cache[u]=vacuum_and_source(u)
        return cache[u]
    # A right arch has the upper terminal forbidden. Horizontal reflection
    # converts a right environment into a left one with supplemented angles.
    m=glue(get(s)[4],get(mirror(s))[2])
    arch=glue(get(s)[3],get(mirror(s))[2])
    # For each nonzero horizontal offset the upper half is obtained by
    # rotating the strip through pi and reversing the ordering of the slots.
    def above(u):
        port={flip(w):v for w,v in get(u[::-1])[2].items()}
        return glue(get(u)[3],port)
    top={w+(source,):x for w,x in get(mirror(s))[0].items()}
    same=glue(get(s)[1],top)
    B=above(s)+above(mirror(s))+same
    return m,B,abs(1-2*cos(3*pi/8)*arch-B)
def main():
    if not __debug__:raise RuntimeError('need assertions')
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(['case','rows','moment','crossing','flux_residual'])
    for n in (1,2,3,4,6,8):
        for name,s in [('regular',(60,)*n),('square',(90,)*n)]+([('mixed',(60,75,90,105)*(n//4)),('supplement',(120,105,90,75)*(n//4)),('reordered',(90,105,60,75)*(n//4))] if n%4==0 else []):
            m,B,e=solve(s)
            w.writerow([name,n,m,B,e]);sys.stdout.flush()
            assert e<1.e-11,(name,n,e)
if __name__=='__main__':main()
