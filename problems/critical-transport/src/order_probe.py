"""Explore single-vertex target order and two-pair inequalities on small polygons."""
import numpy as np,math,subprocess,itertools,csv,sys
from projection import lattice
def table(g,m,delete=None):
    b=len(m); M=len(g)
    edges=[(u,v) for u in range(M) for v in g[u] if u<v and delete not in (u,v)]
    pairs=[(p,q) for p in range(b) for q in range(p+1,b) if delete not in (m[p],m[q])]
    req=f'{M} {len(edges)} {len(pairs)}\n'+''.join(f'{u} {v}\n' for u,v in edges)+''.join(f'{m[p]} {m[q]}\n' for p,q in pairs)
    result=subprocess.run(['build/patch'],text=True,input=req,capture_output=True,check=True)
    Z=np.zeros((b,b))
    for (p,q),line in zip(pairs,result.stdout.splitlines(),strict=True):Z[p,q]=Z[q,p]=float(line.split()[0])
    return Z
def examine(graph):
    g,_,m,*_=graph;b=len(m)
    T=table(g,m)
    worst=(-1,None)
    for a,q,c,d in itertools.combinations(range(b),4):
        val=T[a,c]*T[q,d]/min(T[a,q]*T[c,d],T[a,d]*T[q,c])-1
        if val>worst[0]:worst=val,(a,q,c,d)
    fail=(-1,None)
    for i,v in enumerate(m):
        if len(g[v])==1:continue
        R=table(g,m,v)/np.where(T,T,1)
        for l in range(1,b):
            a=(i+l)%b
            for j in range(l+1,b-1):
                u=(i+j)%b;w=(i+j+1)%b
                val=R[a,w]-R[a,u]
                if val>fail[0]:fail=val,(i,a,u,w)
    return worst,fail
if __name__=='__main__':
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['shape','r','crossing_violation','crossing_marks','avoidance_violation','avoidance_marks'])
    for shape,size in [('hex',2),('hex',3),('skew',3),('tri',5),('tri',6),('ramp',3),('ramp',4)]:
        p,q=examine(lattice(shape,size))
        out.writerow([shape,size,*p,*q]);sys.stdout.flush()
