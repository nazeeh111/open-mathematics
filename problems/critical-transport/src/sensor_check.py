"""Independent integer sums on expanded graphs. The frontier never uses a tile response."""
import sys,csv
from fractions import Fraction as F
from itertools import combinations
from hashlib import sha256
def expand(j,q):
    # Form each elementary triangle, then its actual graph bonds.
    edges=[]; current=[]
    for t in range(3**j):
        a=9*t
        for s in range(3):
            u=a+3*s
            edges.extend([(u,u+1,F(55,100),0),(u,u+2,F(70,100),0),(u+1,u+2,F(83,100),0)])
            edges.append((u+1,a+3*((s+1)%3)+2,q,1))
        orientation=(17*t+t//5+t//3+2)%3
        current.append([a+3*((p+orientation)%3) for p in range(3)])
    while len(current)>1:
        out=[]
        for z in range(0,len(current),3):
            children=current[z:z+3]
            for u,v in combinations(range(3),2):edges.append((children[u][v],children[v][u],q,1))
            out.append([children[i][i] for i in range(3)])
        current=out
    return 9*3**j,edges,current[0][0],current[0][1]

def count(N,edges,a,b,q):
    earlier=[[] for _ in range(N)]
    later=[[] for _ in range(N)]
    assert 0<=min(a,b)<max(a,b)<N
    source=[() for _ in range(N)]
    source[a]=(-2,);source[b]=(-1,)
    for eid,(u,v,t,d) in enumerate(edges):
        if max(u,v)>=N:continue
        earlier[max(u,v)].append(eid)
        later[min(u,v)].append(eid)
    common=1; high=0
    # Each state's key pairs occupied cut edges. Negative indices are exterior legs.
    # Integer entries are weight, weighted number of joining edges, and raw count.
    dp={(): (1,0,1)}
    for i in range(N):
        assert len(earlier[i])+len(later[i])+len(source[i])<=3
        nxt={}; fwd=later[i]
        for e in fwd:common*=edges[e][2].denominator
        choices={}
        for r in range(3):
            choices[r]=[]
            for group in combinations(fwd,r):
                mult=1; deg=0
                for e in fwd:
                    p=edges[e][2]
                    if e in group:mult*=p.numerator;deg+=edges[e][3]
                    else:mult*=p.denominator
                choices[r].append((group,mult,deg))
        for key,(z,d,c) in dp.items():
            arms=list(source[i]);rest=[]
            for e,f in key:
                if e in earlier[i]:
                    if f in earlier[i]:break # would close a loop
                    arms.append(f)
                elif f in earlier[i]:arms.append(e)
                else:rest.append((e,f))
            else:
                if len(arms)>2:continue
                for size in ((0,2) if not arms else (2-len(arms),)):
                    for links,scale,h in choices[size]:
                        conn=arms+list(links)
                        new=tuple(sorted(rest+[tuple(sorted(conn))])) if conn else tuple(rest)
                        Z,D,C=nxt.get(new,(0,0,0))
                        nxt[new]=Z+z*scale,D+(d+h*z)*scale,C+c
        dp=nxt
        high=max(high,len(dp))
    assert set(dp)=={((-2,-1),)}
    z,d,c=next(iter(dp.values()))
    return q*F(z,common),1+F(d,z),c,high

def check():
    def verify(x,code):
        if x is None:return code==''
        blob=f'{x.numerator:x}/{x.denominator:x}'.encode()
        return sha256(blob).hexdigest()==code
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('q depth vertices chord mean avoidance raw_paths max_states verified_values'.split())
    for row in csv.DictReader(open('results/sensor_forecasts.csv')):
        j=int(row['depth']);q=F(row['q'])
        N,edges,a,b=expand(j,q)
        z,mu,paths,high=count(N,edges,a,b,q)
        avoid=count(2*N//3,edges,a,b,q)[0]/z if j else None
        assert N==int(row['vertices'])
        assert verify(z,row['chord_sha']) and verify(mu,row['mean_sha']) and verify(avoid,row['avoid_sha']), (q,j,z,mu,avoid)
        out.writerow([q,j,N,float(z),float(mu),float(avoid) if j else '',paths,high,2+int(j!=0)])
        sys.stdout.flush()
if __name__=='__main__':check()
