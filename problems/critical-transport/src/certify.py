"""Exact integer residual certificates for boundary Green values and positive magnet checks."""
import csv,sys,subprocess,math
from decimal import Decimal,localcontext
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import splu
import geometry as A,holdout as B
def green_bound(g,a,b,W):
    # Compute a dyadic approximation by integer residual refinement.
    ids={v:i for i,v in enumerate(g)}
    N=len(ids); aa,bb=ids[a],ids[b]
    edges=[[ids[u] for u in g[v]] for v in g]
    num=1<<134; rhs=[0]*N;rhs[bb]=3*num
    entries=[(i,i,3) for i in range(N)]+[(i,j,-1) for i,s in enumerate(edges) for j in s]
    row,col,val=zip(*entries)
    lu=splu(coo_matrix((np.array(val,dtype=float),(row,col)),shape=(N,N)).tocsc())
    x=[0]*N
    def residual():
        return [rhs[i]-3*x[i]+sum(x[j] for j in nbr) for i,nbr in enumerate(edges)]
    for _ in range(5):
        d=lu.solve(np.array(residual(),dtype=float))
        x=[z+round(float(w)) for z,w in zip(x,d)]
    e=max(map(abs,residual()))
    barrier=[(v[0]+1)*(W-v[0]) for v in g]
    assert all(3*barrier[i]-sum(barrier[j] for j in nbr)>=2 for i,nbr in enumerate(edges))
    err=e*barrier[aa] # integral upper bound, extra factor two
    assert x[aa]>err*10**27
    return x[aa],err,num
def main():
    requests={}
    for k in range(2,9):
        for family,cases in [('A',A.CASES),('B',B.FORMS+('shiftbase',))]:
            for c in cases:
                if family=='A':
                    val=A.contract_input(k,c,0)
                    data=A.graph(k,c)
                elif c=='shiftbase':
                    vals=B.job(k,'full',0).split()
                    a,b=B.chart(k,'crook')
                    vals[2:4]=map(str,(a,b))
                    val=' '.join(vals)
                    data=(A.graph(k,'full')[0],(a,0),(b,4*k-1))
                else: val,data=B.job(k,c,0),B.graph(k,c)
                requests[k,family,c]=(val,data)
    actual=subprocess.run(['build/parity'],input='\n'.join(x[0] for x in requests.values())+'\n',text=True,capture_output=True,check=True)
    values={}
    for (key,(_,data)),line in zip(requests.items(),actual.stdout.splitlines(),strict=True):
        k,family,c=key
        x,e,N=green_bound(*data,4*k-1)
        values[key]=x,e,N,float(line)
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('k family case green_numerator radius denominator spin_parity'.split())
    for key,info in values.items():out.writerow([*key,*info])
    rwdev=ridev=powerdev=0
    with localcontext() as ctx:
        ctx.prec=48
        for fam,path in [('A','results/forecasts.csv'),('B','results/holdout_forecasts.csv')]:
            for r in csv.DictReader(open(path)):
                k,c=int(r['k']),r['case']
                x,e,N,v=values[k,fam,c]
                X,E,_,V=values[k,fam,'shiftbase' if c=='crook' else 'full']
                w=Decimal(x)/Decimal(X); t=Decimal(v)/Decimal(V)
                rwdev=max(rwdev,abs(float(w/Decimal(r['Rw'])-1)))
                ridev=max(ridev,abs(float(t/Decimal(r['R1'])-1)))
                for p,q in [('walk_pred',w**Decimal('.625')),('spin_pred',t**Decimal('1.25')),('mixed_pred',t**Decimal('.75')*w**Decimal('.25'))]:
                    powerdev=max(powerdev,abs(float(q/Decimal(r[p])-1)))
    assert max(rwdev,ridev,powerdev)<1e-10
    print('max relative deltas walk, spin, power',rwdev,ridev,powerdev,file=sys.stderr)
if __name__=='__main__':main()
