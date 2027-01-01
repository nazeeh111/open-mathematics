"""Uncut fields with the translated electrodes of the asymmetric crook."""
import csv,sys,subprocess,json
import numpy as np
from scipy.linalg import solve
from geometry import graph,contract_input
from holdout import chart
from field import decode
def main(lo=2,hi=8):
    ref={int(r['k']):float(r['chord']) for r in csv.DictReader(open('results/holdout.csv')) if r['case']=='shiftbase' and r['weight']=='0'}
    with subprocess.Popen(['build/field'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as p:
        for k in range(lo,hi+1):
            g,_,_=graph(k,'full')
            x,y=chart(k,'crook')
            w=4*k-1
            a,b=(x,0),(y,4*k-1)
            def run(n=0,start=1,samples=0):
                s=contract_input(k,'full',n,source=start).split()
                s[2:4]=[str(x),str(y)];s[7]=str(samples)
                print(' '.join(s),file=p.stdin,flush=True)
                z,*v=map(float,p.stdout.readline().split())
                assert len(v)==len(g)
                return z,np.asarray(v)
            e0,e=run(1,0);e1,o=run(1)
            Z,v=run(0,1,24)
            assert abs(Z/ref[k]-1)<1e-11
            sample=[decode(p.stdout.readline().strip(),g,a,b,w) for _ in range(24)]
            index={v:i for i,v in enumerate(g)}
            M=3*np.eye(len(g))
            for u in g:
                for j in g[u]:M[index[u],index[j]]=-1
            F=solve(M,np.eye(len(g)),assume_a='pos')
            G=F[index[a]]*F[index[b]]/(F[index[a],index[b]]*F.diagonal())
            I=(o-e)/(1-e)
            assert min(I)>-1.e-11 and max(I)<1+1.e-10
            print(json.dumps(dict(k=k,case='shiftbase',Z=Z,occupancy=v.tolist(),paths=sample,
                                 magnet=I.tolist(),walk=G.tolist(),spin=e1/e0),separators=(',',':')),flush=True)
        p.stdin.close();assert p.wait()==0
if __name__=='__main__':main()
