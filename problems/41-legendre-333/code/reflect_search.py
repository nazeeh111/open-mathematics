"""Checkpointed heuristic search on pairs of real vectors.

No exhausted class is claimed. A batch consists of five independent
starts. The first start has neither a symmetry nor a prescribed profile.
One integer test uses all products, the other uses cyclic bitsets.
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import os
from check_pair import check

D = Path(__file__).resolve().parents[1]
SOURCE = D/'code'/'reflect_search.cpp'
UNITS = (1,73,10,121,211)
PROFILES = (
    (-1,-1,3,-11,-5,17),(-5,3,3,13,-15,3),(-5,1,5,-13,-1,15),
    (-5,-1,7,-15,5,11),(-5,-3,9,-5,-9,15),(-5,-5,11,-13,5,9),
    (-7,-3,11,-13,7,7),(-9,-1,11,-11,1,11),(-9,-1,11,-7,-5,13)
)
CONTROLS = ((9,1,73533,4000,400,500,-1),(37,10,73533,20000,2000,500,-1))


def need(value):
    if not value:
        raise ValueError("invalid reflection run")


def config(batch, unit):
    steps=(40000 if unit==1 else 100000)
    seed=202612140000+batch*131+UNITS.index(unit)
    beta=(500,250,850,350,150,600)[batch%6]
    span=min(steps,(10000,25000,50000,100000)[batch//2%4])
    cls=-1
    if unit!=1 and batch%3!=0:
        j=batch//3*2+batch%3-1
        cls=(1,4)[j%2] if unit in (121,211) else j%9
    return 333,unit,seed,steps,span,beta,cls


def test(parameters,raw):
    n,h,seed,steps,run,beta,cls=parameters
    meta,first,second=raw.splitlines()
    k=list(map(int,meta.split()))
    need(len(k)==10 and tuple(k[:7])==parameters)
    count,at,energy=k[7:]
    need(1<=at<=count<=steps and (count==steps or energy==0))
    need(set(first+second)=={'+','-'} and len(first)==len(second)==n)
    rows=[[1 if c=='+' else -1 for c in word]for word in (first,second)]
    result=check(rows,n)
    need(result['sums']==[1,1])
    for x in rows:
        need(all(x[i]==x[h*i%n]for i in range(n)))
    if cls>=0:
        need(tuple(sum(x[t::3]) for x in rows for t in range(3))==PROFILES[cls])
    bits=[sum((a<0)<<j for j,a in enumerate(x)) for x in rows]
    corr=[]
    for s in range(n):
        hits=sum((v & ((v | (v<<n)) >> s)).bit_count() for v in bits)
        corr.append(2*n-4*(n-1)+4*hits)
    need(corr==result['correlations'])
    need(energy==sum(((x+2)//4)**2 for x in corr[1:n//2+1]))
    need((energy==0)==result['accepted'])
    return rows,k,result


def jobs(batch):
    return [config(batch,h) for h in UNITS]


def verify(text,batches):
    total=0
    best={}
    todo=[*CONTROLS,*(q for j in range(batches) for q in jobs(j))]
    need(len(text)==len(todo))
    for q,raw in zip(todo,text):
        rows,k,res=test(q,raw)
        if q[0]!=333:
            need(res['accepted'])
        else:
            total+=k[7]
            best[q[1]]=min(best.get(q[1],10**9),k[-1])
            if res['accepted']:
                print('SOLUTION',json.dumps(rows))
    print('reflection search: checked',len(todo)-len(CONTROLS),'runs,',total,'iterations, minimum sampled scores',best)
    return best


def evidence():
    dat=json.loads((D/'evidence'/'reflections.json').read_text())
    need(dat['source']==sha256(SOURCE.read_bytes()).hexdigest())
    return verify(dat['records'],dat['batches'])


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--cache',type=Path,default=D/'.replay'/'reflections')
    p.add_argument('--batches',type=int,default=1)
    p.add_argument('--program',type=Path)
    args=p.parse_args()
    need(0<=args.batches<1000000)
    if args.program:
        program=args.program.resolve()
    else:
        from replay import Replay
        program=Replay(args.cache).compile('reflect_search')
    cache=args.cache
    cache.mkdir(exist_ok=True,parents=True)
    digest=sha256(SOURCE.read_bytes()).hexdigest()
    records=[]
    for q in [*CONTROLS,*(v for j in range(args.batches)for v in jobs(j))]:
        tag=sha256((digest+str(q)).encode()).hexdigest()
        path=cache/(tag+'.txt')
        if path.is_file():
            raw=path.read_text()
        else:
            raw=subprocess.check_output([program,*map(str,q)],text=True)
            rows,k,answer=test(q,raw)
            if q[0]!=333:
                need(answer['accepted'])
            tmp=path.with_suffix('.tmp')
            tmp.write_text(raw)
            tmp.replace(path)
            print(k,flush=True)
        records.append(raw)
        if q[0]==333 and test(q,raw)[2]['accepted']:
            rows,k,answer=test(q,raw)
            (cache/'solution.json').write_text(json.dumps(rows)+'\n')
            print(json.dumps(answer))
            return
    verify(records,args.batches)
    out=cache/'summary.json'
    tmp=out.with_suffix('.new')
    tmp.write_text(json.dumps(dict(batches=args.batches,source=digest,records=records),indent=1)+'\n')
    tmp.replace(out)


if __name__=='__main__': main()
