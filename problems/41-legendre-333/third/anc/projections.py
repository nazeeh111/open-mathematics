"""Recover all 111 letters with the prescribed mixed coordinates."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,json,subprocess
import lift
if not __debug__:raise RuntimeError('Enable assertions.')
ROOT=Path(__file__).resolve().parent
EXPECTED='7e9105f76d8cedd947418f23e349d8035f63d81268fa720b6d0b429ef6eeb6ee'
INDEX={pow(2,h,37):h%12 for h in range(36)}

def digest(b):return sha256(b).hexdigest()

def encode(i,row,alt):
    _,A,B=row
    v=[i]
    if alt:
        for a,b in A[:6]:v.extend([a,b])
    else:
        for j in range(1,19):v.extend(A[INDEX[j]])
    for j in range(37):v.extend(B[INDEX.get(j,-1)])
    return (' '.join(map(str,v))+'\n').encode()

def recover(i,row,xy):
    _,A,B=row
    assert len(xy)==74
    def word(t,x):
        a=[]
        for j in range(111):
            u,v=t[INDEX.get(j%37,-1)]
            h,r=divmod(x[j%37]-2*(u+v),3)
            assert not r
            a.append(h+2*(u,v,0)[j%3])
        assert sum(a)==1 and all(abs(y) in (1,3)for y in a)
        return a
    a,b=word(A,xy[:37]),word(B,xy[37:])
    assert a[0]==1 and all(a[j]==-a[-j]for j in range(1,111))
    assert all(sum(x[j]*x[j-s]for x in (a,b)for j in range(111))==668*(s==0)-6 for s in range(111))
    assert all(x[j]==x[10*j%111]for j in range(111)for x in (a,b))
    # Take both inputs to the orientation printed in the paper.
    k,h,d={127:(1,13,1),130:(0,16,-1)}[i]
    u,v=lift.words()[k]
    assert all(a[h*j%111]==u[j]and b[d*h*j%111]==v[j] for j in range(111))
    return k

def search(rows,root,cache,workers,alt):
    stem='rotations'if alt else'sums'
    exe=lift.compile_one(root,stem)
    stamp=(ROOT/(stem+'.cpp')).read_bytes()
    if cache:cache.mkdir(exist_ok=True,parents=True)
    def one(i):
        raw=encode(i,rows[i],alt)
        key=digest(stamp+raw)
        q=cache/(str(i)+'.txt') if cache else None
        if q and q.exists():
            h,data=q.read_bytes().split(b'\n',1)
            assert h.split()[0].decode()==key+digest(data)
        else:
            r=subprocess.run([exe],input=raw,check=True,capture_output=True)
            data=r.stdout
            if q:
                tmp=q.with_suffix('.temporary')
                tmp.write_bytes((key+digest(data)).encode()+b' '+r.stderr.strip()+b'\n'+data)
                tmp.replace(q)
        *records,last=data.decode().splitlines()
        tag,*stats=last.split()
        assert tag==('result'if alt else'done')
        stats=list(map(int,stats))
        assert stats[0]==i and stats[-1]==len(records)
        hits=[]
        for s in records:
            label,k,*v=s.split()
            assert label=='pair'and int(k)==i
            hits.append(recover(i,rows[i],list(map(int,v))))
        return stats,hits
    found=[];counts=[]
    with ThreadPoolExecutor(max_workers=workers)as pool:
        for i,(stats,hits)in enumerate(pool.map(one,range(len(rows)))):
            counts.append(stats[6:]if alt else stats[2:])
            found.extend((i,k)for k in hits)
            if (i+1)%25==0:print(stem,i+1,flush=True)
    print(stem,'totals',list(map(sum,zip(*counts))),'hits',found,flush=True)
    assert sorted(found)==[(127,1),(130,0)]
    return sorted(found)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mixed',type=Path,help='file produced by replay.py --output')
    p.add_argument('--cache',type=Path)
    p.add_argument('--workers',type=int,default=1)
    p.add_argument('--method',choices=('sums','rotations','both'),default='sums')
    arg=p.parse_args()
    raw=arg.mixed.read_bytes()
    assert arg.workers>0 and digest(raw)==EXPECTED
    rows=json.loads(raw)
    assert len(rows)==308
    with TemporaryDirectory()as tmp:
        for m in ('sums','rotations'):
            if arg.method in (m,'both'):
                folder=arg.cache/m if arg.cache else None
                search(rows,Path(tmp),folder,arg.workers,m=='rotations')
if __name__=='__main__':main()
