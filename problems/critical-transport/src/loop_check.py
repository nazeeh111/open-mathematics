"""Exhaustive dual spin assignments on a tiny rectangle as a check on the seam computation."""
from geometry import graph,layout
from nesting_predict import center,xy
import numpy as np,math,subprocess
from collections import Counter
def check(k=2):
    G,_,_=graph(k,'full')
    edges={tuple(sorted((v,u))):i for i,(v,u) in enumerate((v,u) for v in G for u in G[v] if u>v)}
    def e(u,v):return 1<<edges[tuple(sorted((u,v)))]
    faces=[]
    for x,y in G:
        if (x+y)%2==0:continue
        if not all((x+i,y+j) in G for i in (-1,0,1) for j in (0,1)): continue
        b=[(x-1,y),(x,y),(x+1,y),(x+1,y+1),(x,y+1),(x-1,y+1)]
        faces.append(sum(e(i,j) for i,j in zip(b,b[1:]+b[:1])))
    assert len(faces)==len(edges)-len(G)+1==18
    adjacent=[0]*len(edges)
    for (v,u),j in edges.items():
        for p in (v,u):
            for q in G[p]:adjacent[j]|=e(p,q)
    def ray(z):
        return sum(e((x,y),(x,y+1)) for x,y in G if x<z[0] and y==z[1] and (x+y)%2==0)
    A=ray(center(k));B,C=map(ray,xy(k));stats=Counter();mask=0
    for code in range(1<<len(faces)):
        if code:mask^=faces[(code&-code).bit_length()-1]
        left=mask;loops=depth=joint=0
        while left:
            loops+=1;todo=left&-left;blob=0
            while todo:
                bit=todo&-todo;blob|=bit;left^=bit
                todo=(todo|adjacent[bit.bit_length()-1])&left
            depth+=(A&blob).bit_count()%2
            joint+=((B&blob).bit_count()%2)*((C&blob).bit_count()%2)
        stats[mask.bit_count(),loops,depth,joint]+=1
    out=[]
    for n in (.5,1.,1.5,2.):
        x=1/math.sqrt(2+math.sqrt(2-n));h=np.zeros(18)
        for (l,j,d,b),cnt in stats.items():
            val=cnt*x**l*n**j;h[d]+=val;h[b+9]+=val
        den=h[:9].sum()
        cmd=' '.join(map(str,[k,n,*[v for t in layout(k,'full')[-1][:2*k] for v in t]]))
        reply=subprocess.check_output(['build/loops'],input=cmd+'\n',text=True)
        z,terms,*dist=map(float,reply.split())
        assert abs(z/den-1)<1.e-12 and max(abs(h/den-np.array(dist)))<1.e-12
        out.append((n,den,max(abs(h/den-np.array(dist)))))
    print(out)
if __name__=='__main__':check()
