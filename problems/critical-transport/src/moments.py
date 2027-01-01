"""Compare an averaged spin 11/8 edge sum with a signed boundary moment of spin 5/8."""
import csv,sys,cmath,math
import numpy as np
from projection import lattice
from angles import read

def table(m,data):
    base,left=data[m,0]
    A=np.zeros((3*m,3*m))
    for i in range(3):
        ids=np.arange(m)+i*m
        nxt=(ids+m)%(3*m)
        A[np.ix_(ids,ids)]=base
        A[np.ix_(ids,nxt)]=left[::-1]
        A[np.ix_(nxt,ids)]=left[::-1].T
    return A
def boundary(graph,Z,s,power):
    g,C,b,t,theta=graph
    pos=C-0 # centers in port-pitch units
    z=pos[b]-1j*math.sqrt(3)*t/6
    e=z-z[s];d=max(abs(e))
    M=np.dot(abs(e),Z[s])
    A=theta-theta[s]-math.pi+2*math.pi*(np.arange(len(b))<s)
    F=Z[s]*np.exp(1j*(3/8)*A)
    return M,np.dot(F,e**power)/d**(power-1),z
def bulk(graph,s,power):
    # Independent exhaustive search of all prefixes. Each may terminate at
    # either end of an internal half-bond. The trivial chord is included.
    G,z,b,t,theta=graph
    ports=z[b]-1j*math.sqrt(3)*t/6
    ends=[[] for _ in G]
    for i,v in enumerate(b):ends[v].append(i)
    source=ports[s];eta=1j*t[s]
    d=max(abs(ports-source))
    x=1/math.sqrt(2+math.sqrt(2))
    def f(y):return (y-source)**power/d**(power-1)
    def walk(past,cur,heading,turn,w):
        u=z[cur];tot=0j
        for v in G[cur]:
            if v==past[-1]:continue
            h=z[v]-u
            a=turn+cmath.phase(h/heading)
            tot+=abs(h)*(f(z[v])-f(u))/h*w*cmath.exp(1j*11/8*a)
            if v not in past:tot+=walk(past+[cur],v,h,a,w*x)
        for j in ends[cur]:
            if j==s:continue
            h=ports[j]-u
            a=turn+cmath.phase(h/heading)
            tot+=abs(h)*(f(ports[j])-f(u))/h*w*cmath.exp(1j*11/8*a)
        return tot
    # The starting external half-bond has the trivial prefix, weight one.
    init=z[b[s]]-source
    return eta*(abs(init)*f(z[b[s]])/init+walk([-1],b[s],eta,0.,x))
def main():
    arr=read()
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('shape size source moment mass signed_real signed_imag relative'.split())
    for m in range(2,18):
        D=lattice('tri',m)
        T=table(m,arr)
        for a in sorted(set((m//2,m//4))):
            for p in range(1,5):
                mass,u,_=boundary(D,T,a,p)
                if m<=5:
                    v=bulk(D,a,p)
                    assert abs(u-v)<1e-11,(m,a,p,u,v)
                out.writerow(['tri',m,a,p,mass,u.real,u.imag,abs(u)/mass])
    rows=list(csv.DictReader(open('results/polygon.csv')))
    for form,r in sorted({(x['shape'],int(x['r'])) for x in rows}):
        D=lattice(form,r);b=len(D[2])
        Z=np.zeros((b,b))
        for x in rows:
            if x['shape']==form and int(x['r'])==r:
                i,j=int(x['s']),int(x['t']);Z[i,j]=Z[j,i]=float(x['truth'])
        for p in range(1,5):
            a=r//2
            mass,u,_=boundary(D,Z,a,p)
            out.writerow([form,r,a,p,mass,u.real,u.imag,abs(u)/mass])
if __name__=='__main__':main()
