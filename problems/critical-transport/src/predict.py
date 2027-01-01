"""Phase A. No polymer path code. Ising by parity on the frontier, walk by a sparse solve."""
from geometry import graph,layout,CASES
import numpy as np
from scipy.sparse import coo_matrix, eye
from scipy.sparse.linalg import spsolve
import csv,sys,math

def green(k,case):
    g,a,b=graph(k,case)
    m={v:i for i,v in enumerate(g)}
    i,j=zip(*((m[v],m[u]) for v in g for u in g[v]))
    N=len(g)
    mat=3*eye(N,format='csc')-coo_matrix((np.ones(len(i)),(i,j)),shape=(N,N)).tocsc()
    rhs=np.zeros(N); rhs[m[b]]=3.
    f=spsolve(mat,rhs)
    assert np.max(abs(mat@f-rhs))<2e-13
    return f[m[a]]

def spin(k,case):
    W,H,a,b,rows=layout(k,case)
    t=1/math.sqrt(3)
    # At each vertex remember the incoming horizontal edge and its vertical pair.
    # For a down socket, the old bit is the incoming vertical edge.
    # For an up socket, choose an outgoing vertical edge. Count it when it leaves.
    # Carry two sectors, vacant and with odd sources a,b.
    m=(W+1)//2
    bits=np.arange(1<<m)
    z=np.zeros((2,2,len(bits)))
    z[:,0,0]=1.
    for y,(lo,hi) in enumerate(rows):
        if y%2==0:
            assert not z[:,:,len(bits)//2:].any()
            z[:,:,::2]=z[:,:,:len(bits)//2].copy()
            z[:,:,1::2]=0.
        for x in range(W):
            j=(x+(1-y%2))//2
            l=1<<j
            occ=(bits&l)!=0
            alive=lo<=x<hi
            z2=np.zeros_like(z)
            odd=(x,y) in (a,b)
            if not alive:
                if (x+y)%2: z2[:,0,~occ]=z[:,0,~occ]
                else: z2[:,0]=z[:,0]
            elif (x+y)%2:
                for h in range(2):
                    for d in range(2):
                        ix=bits[occ==d]
                        for s in (0,1):
                            r=h^d^(s*odd)
                            z2[s,r,ix-d*l]+=t**r*z[s,h,ix]
            else:
                ix=bits[~occ]
                for h in range(2):
                    for u in range(2):
                        for s in (0,1):
                            r=h^u^(s*odd)
                            z2[s,r,ix+u*l]+=t**(r+u)*z[s,h,ix]
            z=z2
        z[:,1]=0
    return z[1,0,0]/z[0,0,0]

def spin_resolvent(k,case):
    g,a,b=graph(k,case)
    tab={(v,u):i for i,(v,u) in enumerate((v,u) for v in g for u in g[v])}
    def z(v):
        x,y=v
        return complex(math.sqrt(3)/2*x,1.5*y+(-1)**(x+y)/4)
    t=1/math.sqrt(3)
    def phase(d,e):
        return (e/d/abs(e/d))**0.5
    I=[]; J=[]; D=[]; rhs=np.zeros(len(tab),complex)
    for (v,u),i in tab.items():
        d=z(u)-z(v)
        for w in g[u]:
            if w!=v:
                I.append(i); J.append(tab[u,w]); D.append(t*phase(d,z(w)-z(u)))
        if u==b: rhs[i]=phase(d,1j)
    M=eye(len(tab),format='csc',dtype=complex)-coo_matrix((D,(I,J)),shape=(len(tab),len(tab))).tocsc()
    f=spsolve(M,rhs)
    assert np.max(abs(M@f-rhs))<2e-12
    ans=sum(t*phase(1j,z(w)-z(a))*f[tab[a,w]] for w in g[a])
    assert abs(ans.imag)<2e-11
    return float(ans.real)
def main():
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('k case vertices green spin Rw R1 walk_pred spin_pred mixed_pred'.split())
    for k in range(2,9):
        for case in CASES:
            g=green(k,case); s=spin_resolvent(k,case)
            if k<=5: assert abs(spin(k,case)-s)<2e-12,(k,case,s,spin(k,case))
            if case=='full': G,S=g,s
            w,t=g/G,s/S
            out.writerow([k,case,len(graph(k,case)[0]),g,s,w,t,w**.625,t**1.25,t**.75*w**.25])
            sys.stdout.flush()
if __name__=='__main__': main()
