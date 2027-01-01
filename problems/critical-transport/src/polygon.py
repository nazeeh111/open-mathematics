"""Blind evaluation on held-out polygons. Reduce equivalent pairs by verified isometries."""
import numpy as np
import math,csv,sys,subprocess
from projection import lattice,constraints,divergence
from learn import TEST
def actions(graph):
    g,z,ports,tan,_=graph
    q=z-z.mean()
    p=q[ports]-1j*math.sqrt(3)*tan/6
    def locate(new,old):
        d=abs(new[:,None]-old[None,:])
        m=d.argmin(1)
        if len(set(m))!=len(old) or d.min(1).max()>1e-8:return None
        return m
    for flip in (False,True):
        for turn in range(6):
            def f(u):return np.exp(np.pi*1j*turn/3)*(u.conj() if flip else u)
            v=locate(f(q),q)
            if v is None:continue
            a=locate(f(p),p)
            assert a is not None and np.all(v[ports]==ports[a])
            assert all(set(v[g[i]])==set(g[v[i]]) for i in range(len(g)))
            yield a

def generate(graph):
    g,z,m,*_=graph; ps=list(actions(graph))
    pairs=list(zip(*np.triu_indices(len(m),1)))
    def group(st):
        s,t=st
        return min(tuple(sorted((a[s],a[t]))) for a in ps)
    groups=[group(st) for st in pairs]
    reps=sorted(set(groups))
    edges=[(i,j) for i in range(len(g)) for j in g[i] if i<j]
    width=max(sum(i<=u<j for i,j in edges) for u in range(len(g)))
    assert width<=14
    s=f'{len(g)} {len(edges)} {len(reps)}\n'
    s+=''.join(f'{i} {j}\n' for i,j in edges)+''.join(f'{m[i]} {m[j]}\n' for i,j in reps)
    return pairs,groups,reps,s,width

def measure():
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('shape r s t truth peak rep_s rep_t'.split())
    for shape,r in sorted(TEST,key=lambda p:len(lattice(*p)[0])):
        graph=lattice(shape,r)
        pairs,groups,reps,s,width=generate(graph)
        print(shape,r,width,len(reps),file=sys.stderr,flush=True)
        lines=subprocess.run(['build/patch'],input=s,text=True,capture_output=True,check=True).stdout.splitlines()
        d={k:(float(l.split()[0]),int(l.split()[1])) for k,l in zip(reps,lines,strict=True)}
        Z=np.array([d[k][0] for k in groups])
        A,b,c=constraints(graph)
        assert np.max(abs(A@(Z*c)-b))<2e-11, (shape,r,np.max(abs(A@(Z*c)-b)))
        for (i,j),key in zip(pairs,groups):
            out.writerow([shape,r,i,j,*d[key],*key])
        sys.stdout.flush()

def evaluate():
    def read(filename):
        return {(d['shape'],int(d['r']),int(d['s']),int(d['t'])):d for d in csv.DictReader(open('results/'+filename+'.csv'))}
    X=read('polygon_forecasts'); Y=read('diverse_forecasts'); Z=read('polygon')
    assert set(X)==set(Y)==set(Z)
    methods=['walk','spin','mixed','learned','diverse']
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('shape r method pairs rms_log max_log L1 entropy improvement balance_err'.split())
    for shape,r in TEST+[('all',0)]:
        keys=[k for k in X if (k[0],k[1])==(shape,r) or r==0]
        c=np.concatenate([constraints(lattice(*pair))[2] for pair in (TEST if r==0 else [(shape,r)])])
        actual=np.array([float(Z[k]['truth']) for k in keys])
        for m in methods:
            raw=np.array([float((X if m!='diverse' else Y)[k][m]) for k in keys])
            projected=np.array([float((X if m!='diverse' else Y)[k][m+'_project']) for k in keys])
            P=actual*c;R=raw*c;Q=projected*c
            benefit=divergence(P,R)-divergence(P,Q)
            assert abs(benefit-divergence(Q,R))<1e-9
            for name,v in [(m,raw),(m+'_project',projected)]:
                err=np.log(v/actual)
                if r:
                    A,b,_=constraints(lattice(shape,r)); resid=max(abs(A@(c*v)-b))
                else:resid=''
                out.writerow([shape,r,name,len(keys),np.mean(err**2)**.5,max(abs(err)),np.mean(abs(actual-v)),divergence(P,c*v),benefit if name!=m else 0,resid])
if __name__=='__main__':{'measure':measure,'evaluate':evaluate}[sys.argv[1]]()
