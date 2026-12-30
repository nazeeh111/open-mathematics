"""Disjoint ranges of nonzero orbit sums, with a resumable certificate."""
from hashlib import sha256
from pathlib import Path
from collections import Counter
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
from tempfile import TemporaryDirectory
from itertools import product
import argparse,subprocess,time
import lift
if not __debug__:raise RuntimeError('Enable assertions.')
HERE=Path(__file__).resolve().parent
SOURCE=HERE/'changes.cpp'
def digest(x):return sha256(x).hexdigest()

def trial(i,S,p,x,threshold):
    import defects
    s=[int(v) for v in S];p=[int(v)for v in p]
    sv=[j if z==1 else -j for j,z in enumerate(s,1)if z]
    M=defects.Model(i,sv)
    assert len(x)==M.m+4 and x[-1]=='1' and x[-2]!='0' and x[-3]!='0'
    g=1 if x[-2]=='1' else -1
    t=1 if x[-3]=='1' else -1
    c=[(int(z)*g)%3 for z in x[:M.m]]
    P=M.signs(p,c,g,t,int(x[-4]))
    errors=lift.certify(P,M.pair)
    assert errors
    a,b=map(lift.decode,P)
    assert min(sum(a[j]!=a[u*j%333]for j in range(333))+
               sum(b[j]!=b[(u*j+111*v)%333]for j in range(333))
               for u,v in product((10,121,232),range(3)))<=2*threshold
    return len(errors)

def run(exe,cache,workers,threshold):
    assert threshold==41
    lines=(HERE/'pairs.txt').read_bytes().splitlines()
    pairs=[b'\n'.join(lines[i:i+2])+b'\n'for i in (0,2)]
    key=[digest(SOURCE.read_bytes()+raw)for raw in pairs]
    sizes=[3**10,3**11]
    def one(task):
        i,a,b=task
        tag=digest(str((key[i],a,b,threshold)).encode())
        path=cache/(tag+'.changes')if cache else None
        if path and path.exists():
            meta,data=path.read_bytes().split(b'\n',1)
            h,t=meta.split()
            assert h.decode()==digest(tag.encode()+data)
        else:
            z=subprocess.run([exe,str(a),str(b),str(threshold)],input=pairs[i],capture_output=True)
            if z.returncode:raise ValueError((task,z.stderr[-500:]))
            data=z.stdout;t=z.stderr.strip()
        *entries,last=data.decode().splitlines()
        assert last.startswith('total ')
        l,r,w,y,k,q,passed=map(int,last.split()[1:])
        assert l==a and r==b and 0<=passed<=q and 0<=k<=y
        wt=Counter();dist=Counter();failures=Counter();actions=[]
        for row in entries:
            code,*v=row.split()
            if code=='weight':
                h,j,times=map(int,v)
                assert 0<2*h+j<=threshold//2
                wt[h,j]+=times
            elif code=='score':
                d,times=map(int,v)
                assert 0<d<=threshold
                dist[d]+=times
            elif code=='actions':
                actions=list(map(int,v))
            else:
                assert code=='candidate'
                failures[trial(i,*v,threshold)]+=1
        assert sum(wt.values())==w and sum(dist.values())==sum(actions)==y
        assert len(actions)==9 and sum(failures.values())==passed
        if path and not path.is_file():
            tmp=path.with_suffix('.tmp')
            tmp.write_bytes(digest(tag.encode()+data).encode()+b' '+t+b'\n'+data)
            tmp.replace(path)
        return i,wt,dist,actions,[w,y,k,q,passed],failures,float(t)
    jobs=[(i,a,min(a+1458,b))for i,b in enumerate(sizes)for a in range(0,b,1458)]
    jobs.reverse()
    wt=[Counter(),Counter()];dist=[Counter(),Counter()]
    failures=[Counter(),Counter()]
    totals=[[0]*5,[0]*5];actions=[[0]*9,[0]*9]
    cpu=0;done=0
    with ThreadPoolExecutor(max_workers=workers)as pool:
        live=set()
        while live or jobs:
            while jobs and len(live)<workers:live.add(pool.submit(one,jobs.pop()))
            ready,live=wait(live,return_when=FIRST_COMPLETED)
            for job in ready:
                i,v,d,m,z,f,t=job.result()
                wt[i].update(v);dist[i].update(d);failures[i].update(f)
                totals[i]=[x+y for x,y in zip(totals[i],z)]
                actions[i]=[x+y for x,y in zip(actions[i],m)]
                cpu+=t;done+=1
                if done<5 or done%8==0:print(done,totals,round(cpu,2),time.ctime(),flush=True)
    for j,pair in enumerate(lift.words()):
        P=lift.Problem(pair)
        _,_,_,_,_,rows=next(lift.polynomials(P))
        spec=lift.distribution(P,rows,exe.parent,cache)
        assert {(a,b):2*h for (a,b),h in wt[j].items()}=={(a,b):h for (a,b),h in spec.items()if 2*a+b<=threshold//2}
        print('Input',j,'count',totals[j],'actions',actions[j],'failed lags',failures[j],flush=True)
        print('Distances',sorted(dist[j].items()),flush=True)
    print('CPU',round(cpu,2),flush=True)
    return totals

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cache',type=Path)
    p.add_argument('--workers',type=int,default=1)
    a=p.parse_args()
    if a.cache:a.cache.mkdir(exist_ok=True,parents=True)
    assert a.workers>0
    with TemporaryDirectory()as root:
        lift.compile_one(Path(root),'weights')
        run(lift.compile_one(Path(root),'changes'),a.cache,a.workers,41)
if __name__=='__main__':main()
