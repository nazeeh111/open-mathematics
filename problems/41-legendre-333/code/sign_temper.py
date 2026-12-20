"""Independent integer checks for exact 333-sign lifts and the search controls."""
from pathlib import Path
from hashlib import sha256
from itertools import combinations
from collections import Counter
import json,random,sys,subprocess,time
if not __debug__:raise SystemExit("Run with assertions enabled.")
C=Path(__file__).resolve().parent
E=C.parent/'evidence'
sys.path.insert(0,str(C))
import check_pair
def digest(v):return sha256(v).hexdigest()
def encode(a):return json.dumps(a,separators=(',',':')).encode()+b'\n'
def signs(row):return ''.join('+'if a==1 else '-'for a in row)
def projection(row,t):return [sum(row[i::t])for i in range(t)]
def independent(pair,n=333):
    report=check_pair.check(pair,n)
    d=[0]*n
    for a in pair:
        u=[i for i,v in enumerate(a)if v<0]
        assert len(u)==(n-1)//2
        for i in u:
            for j in u:d[(j-i)%n]+=1
    assert report['correlations']==[4*v+4-2*n for v in d]
    scores=[v-(n-3)//2 for v in d[1:]]
    assert report['accepted']==(not any(scores)) and sum(scores)==0
    return [sum(v*v for v in scores)//2,len(report['failed_lags']),max(map(abs,scores))],report
def lifts(x,n,rng):
    m=len(x)
    assert n%m==0 and sum(x)==1
    res=[1]*n
    for i,v in enumerate(x):
        for k in rng.sample(range(n//m),(n//m-v)//2):res[k*m+i]=-1
    assert projection(res,m)==x
    return res
def positive(n):
    if n==37:
        a=[1 if i==0 or pow(i,18,37)==1 else -1 for i in range(n)]
        return [a,[1]+[-v for v in a[1:]]]
    assert n==9
    book={}
    for s in combinations(range(9),4):
        a=[1-2*int(i in s)for i in range(9)]
        w=tuple(sum(a[i]*a[(i+j)%9]for i in range(9))for j in range(1,5))
        b=book.get(tuple(-2-v for v in w))
        if b:return [a,b]
        book[w]=a
    raise AssertionError
def initial(n,t,source,key):
    if n!=333:return positive(n)
    rand=random.Random(key)
    if source=='eight':
        xy=json.loads((E/'eight-pair.json').read_bytes())
        return [lifts(x,n,rand)for x in xy]
    if source=='free':return [lifts([1],333,rand)for _ in range(2)]
    if source=='cubic':
        xy=json.loads((E/'sharp-111.json').read_bytes())
        assert len(xy)==2
        return [lifts(x,n,rand)for x in xy]
    a=json.loads((E/'witnesses'/(source+'.json')).read_bytes())
    independent(a)
    return a

def parse(raw,pair,n,t,key):
    lines=raw.decode().splitlines()
    assert len(lines)==3 and lines[0].startswith('full ')
    meta=list(map(int,lines[0].split()[1:]))
    assert len(meta)==9 and meta[:3]==[n,t,key]
    assert all(len(s)==n and set(s)<={'+','-'}for s in lines[1:])
    a=[[1 if c=='+'else -1 for c in line]for line in lines[1:]]
    assert [projection(row,t)for row in pair]==[projection(row,t)for row in a]
    score,report=independent(a,n)
    assert score[0]==meta[-1]
    if n!=333:assert report["accepted"] and a==pair
    return a,score,report

def run(exe,folder,jobs):
    folder.mkdir(exist_ok=True,parents=True)
    sources=[digest(p.read_bytes())for p in (C/'sign_temper.cpp',C/'sign_temper.py',C/'check_pair.py')]
    for spec in jobs:
        n,t,source,r,it,m,lo,hi,key=spec
        pair=initial(n,t,source,key)
        payload=(' '.join(map(str,(n,t,r,it,m,lo,hi,key)))+'\n'+'\n'.join(map(signs,pair))+'\n').encode()
        stamp=[spec,sources,digest(payload)]
        dest=folder/f'{key}.json'
        if dest.exists():
            header,h,data=json.loads(dest.read_bytes())
            raw=data.encode()
            assert header==stamp and digest(raw)==h
            cached=True
        else:
            raw=subprocess.check_output([exe],input=payload)
            cached=False
        a,score,check=parse(raw,pair,n,t,key)
        if not cached:
            tmp=dest.with_suffix('.tmp')
            tmp.write_bytes(encode([stamp,digest(raw),raw.decode()]))
            tmp.replace(dest)
        print('cache'if cached else 'real',time.ctime(),key,n,t,source,score,raw.splitlines()[0],flush=True)
        if n==333 and check["accepted"]:
            b=folder/f'pair-{key}.json'
            b.write_bytes(encode(a))
            assert independent(json.loads(b.read_bytes()))[1]['accepted']
            (folder/f'lags-{key}.json').write_bytes(encode(check))
            print('FOUND',b,flush=True)
            return
def jobs(first,last,steps):
    for k,n in enumerate((9,37)):
        yield [n,1,'control',2,10,100,1,300,3500000+k]
    for j in range(first,last):
        t,v=[(37,'eight'),(1,'eight'),(1,'free'),(111,'trivial'),(37,'id3-axes'),(1,'id4'),(111,'id5'),(1,'id3-axes'),(1,'trivial'),(111,'cubic')][j%10]
        lo,hi=[(50,380),(39,230),(64,500),(15,210)][j//10%4]
        yield [333,t,v,16,steps,288,lo,hi,3500100+10000*steps+j]
if __name__=='__main__':
    exe,folder,first,last,it=sys.argv[1:]
    run(exe,Path(folder),list(jobs(int(first),int(last),int(it))))
