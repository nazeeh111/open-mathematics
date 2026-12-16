"""Evaluate and replay recorded spectral searches.
Each trial is independent and accepts only an exact sign certificate.
"""
import json
from hashlib import sha256
from pathlib import Path
import argparse,subprocess
from check_pair import check
from lift import project
if not __debug__:
    raise SystemExit("Run with assertions enabled.")
E=Path(__file__).resolve().parents[1]/'evidence'
C=(E/'cosines.txt').read_bytes().strip()+b'\n'
names={1:'trivial',10:'id3-axes',73:'id1-axes',121:'id4',211:'id5'}
def sample(n):
    if n==37:
        s={j*j%37 for j in range(1,37)}
        v=[1 if i in s else -1 for i in range(1,37)]
        return [[1]+v,[1]+[-a for a in v]]
    if n==111:
        p=223
        g=next(t for t in range(2,p)if all(pow(t,222//q,p)!=1 for q in [2,3,37]))
        s={j*j%p for j in range(p)}
        def row(d):
            x=[1 if (pow(g,2*i+d,p)+1)%p in s else -1 for i in range(n)]
            return [i*sum(x)for i in x]
        return [row(0),row(1)]
    return [[-1]*(n//2)+[1]*(n-n//2)]*2
def base(n,h):
    if n!=333:return sample(n)
    y=json.loads((E/'witnesses'/(names[h]+'.json')).read_text())
    def center(w):
        i=sum(t*j for j,t in enumerate(w))%n
        return w[i:]+w[:i]
    return list(map(center,y))
def encode(p):
    return ''.join(''.join('+'if x==1 else '-'for x in w)+'\n'for w in p)
def plan():
    yield (37,1,0,100,35,0,1)
    yield (111,1,0,100,65,0,2)
    yield (9,1,0,10000,50,3*32768,3)
    yield (37,1,0,25000,40,4*32768,4)
    yield (111,1,0,10000,50,43000,5)
    for k,(beta,noise) in enumerate(((40,4*32768),(70,24000),(105,64000),(22,95000))):
        for i,(h,mode) in enumerate(((1,0),(10,0),(121,0),(211,0),(73,0),(1,1),(1,2),(10,1),(73,1))):
            yield (333,h,mode,40000,beta,noise,16000+k*100+i)
def source(x):
    return C+(' '.join(map(str,x))+'\n'+encode(base(*x[:2]))).encode()
def score(p,n):
    a=check(p,n)
    assert a['sums']==[1,1]
    v=[(k+2)//4 for k in a['correlations'][1:]]
    return a,(sum(t*t for t in v)//2,len(a['failed_lags']),max(map(abs,v)))
def examine(x,out):
    n,h,m,it,beta,noise,seed=x
    d,*rows=out.splitlines()
    args=list(map(int,d.split()))
    assert args[:6]==list(x[:6]) and len(args)==12 and 0<=args[7]<it
    assert all(set(w)=={'+','-'}for w in rows)
    pair=[[1 if c=='+'else -1 for c in v]for v in rows]
    info,stat=score(pair,n)
    assert list(stat)==args[8:11] and info['accepted']==(args[8]==0)
    if not noise:assert pair==base(n,h)and info['accepted']
    assert len(pair)==2 and all(len(w)==n for w in pair)
    assert 0<=args[6] and args[-1]>=0
    masks=[sum((t<0)<<i for i,t in enumerate(row)) for row in pair]
    assert [2*n-4*(n-1)+4*sum((v&((v|(v<<n))>>s)).bit_count()for v in masks)
            for s in range(n)]==info['correlations']
    for a,b in zip(pair,base(n,h)):
        assert all(a[i]==a[h*i%n]for i in range(n))
        if m:assert project(a,9 if m==1 else n//3)==project(b,9 if m==1 else n//3)
    return info['accepted'],stat[0],pair


def digest(data):
    return sha256(data).hexdigest()


def evidence():
    cfg=json.loads((E/'rrr.json').read_bytes())
    assert cfg['source']==digest(Path(__file__).with_suffix('.cpp').read_bytes())
    assert len(cfg['runs'])==len(list(plan()))==41
    best={}
    for x,(k,s) in zip(plan(),cfg['runs']):
        assert digest(source(x))==k
        ok,c,pair=examine(x,s)
        if x[0]==9:assert ok
        if x[0]!=333:continue
        if ok:print('Solution',pair)
        best[x[1:3]]=min(c,best.get(x[1:3],10**9))
    print('RRR: 36 trials at 333, minimum scores by multiplier and projection',best)
    return best


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cache',type=Path,default=E.parent/'.replay'/'rrr')
    p.add_argument('--extra',type=int,default=0,
                   help='additional batches of 9 trials, different seeds')
    args=p.parse_args()
    assert args.extra>=0
    from replay import Replay
    state=Replay(args.cache)
    program=state.compile('rrr')
    jobs=list(plan())
    for i in range(args.extra):
        for template in list(plan())[-9:]:
            n,h,m,k,beta,noise,seed=template
            jobs.append((n,h,m,k,beta,noise,seed+100*(i+1)))
    for j,x in enumerate(jobs):
        data=source(x)
        src=state.folder/('input-'+str(j))
        if not src.is_file()or src.read_bytes()!=data:src.write_bytes(data)
        result=state.job(f'trial-{j}',[program],stdin=src)
        ok,c,pair=examine(x,result.read_text())
        print(j,x,c,flush=True)
        if x[0]==333 and ok:
            path=state.folder/'solution.json'
            path.write_text(json.dumps(pair)+'\n')
            print('Solution',path)
            return


if __name__=='__main__':
    main()
