"""Exact occupation fields, directly sampled paths and two other deletion responses."""
import csv,sys,json,subprocess
import geometry as A,holdout as B
import numpy as np
from scipy.linalg import solve

def decode(raw,g,a,b,w):
    adj={v:[] for v in g}
    for key,d in enumerate(raw):
        x,y=key%w,key//w
        for val,nbr in [(1,(x+1,y)),(2,(x,y+1))]:
            if (not int(d)&val) or ((x,y)==b and val==2): continue
            assert nbr in g[x,y]
            adj[x,y].append(nbr)
            adj[nbr].append((x,y))
    assert len(adj[a])==len(adj[b])==1
    path=[a]
    while path[-1]!=b:
        avail=[v for v in adj[path[-1]] if v not in path]
        assert len(avail)==1
        path.extend(avail)
    assert 2*(len(path)-1)==sum(map(len,adj.values()))
    return [x+w*y for x,y in path]
def rw(k):
    g,a,b=A.graph(k,'full')
    ix={v:i for i,v in enumerate(g)}
    mat=3*np.eye(len(g))
    for v in g:
        for u in g[v]:
            mat[ix[v],ix[u]]=-1
    G=solve(mat,np.eye(len(g)),assume_a='pos')
    return G[ix[a]]*G[ix[b]]/(G[ix[a],ix[b]]*G.diagonal())
def run(lo,hi):
    with subprocess.Popen(['build/field'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as p:
        rows={(int(d['k']),d['case']):d for d in csv.DictReader(open('results/polymer.csv'))}
        rows.update({(int(d['k']),d['case']):d for d in csv.DictReader(open('results/holdout.csv')) if d['weight']=='0' and d['case']!='full'})
        def compute(line):
            print(line,file=p.stdin,flush=True)
            z,*occ=map(float,p.stdout.readline().split())
            f=np.array(occ)
            assert min(f)>-1e-10 and max(f)<1+1e-10
            return z,f
        for k in range(lo,hi+1):
            w,h=4*k-1,4*k
            z0,e=compute(A.contract_input(k,'full',1,source=0))
            z1,o=compute(A.contract_input(k,'full',1))
            R=(o-e)/(1-e)
            gf=rw(k)
            assert min(R)>-1e-11
            for c in A.CASES+B.FORMS[1:]:
                if c in A.CASES:
                    g,a,b=A.graph(k,c)
                    line=A.contract_input(k,c,0)
                else:
                    g,a,b=B.graph(k,c)
                    line=B.job(k,c,0)
                job=line.split();job[7]='24'
                z,occ=compute(' '.join(job))
                assert abs(z/float(rows[k,c]['chord'])-1)<1e-10
                if c in A.CASES:assert abs(sum(occ)-1-float(rows[k,c]['open_length']))<1e-8
                samples=[decode(p.stdout.readline().strip(),g,a,b,w) for _ in range(24)]
                item={'k':k,'case':c,'Z':z,'occupancy':occ.tolist(),'paths':samples}
                if c=='full':item.update(magnet=R.tolist(),walk=gf.tolist(),spin=z1/z0)
                print(json.dumps(item,separators=(',',':')),flush=True)
        p.stdin.close()
        assert p.wait()==0
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
