"""Verify the opposite-pair bounds with exact integer arithmetic."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import argparse,json,lzma
import central,check_axes as C,ec_proofs

if not __debug__:raise RuntimeError("Enable assertions.")
HERE=Path(__file__).resolve().parent
def unpack(p):return json.loads(lzma.decompress(p.read_bytes()))
def pack(x):return (json.dumps(x,separators=(',',':'))+'\n').encode()
def digest(x):return sha256(x).hexdigest()

def combine(rows,primes):
    counts=Counter()
    hist=Counter()
    gaps=[]
    for key,row in rows:
        a,b=key
        m=C.mass(a)+C.mass(b)
        if not m:
            assert row==0
            continue
        tag,z=C.check(key,row,primes)
        counts[m,tag]+=1;gaps.extend(z)
        if tag=='multiple':
            hist[m,'examples']+=len(z)
            hist[m,'norms']+=len(row[1])
            hist[m,'splits']+=sum(isinstance(w,dict)for q,w in row[1])
    return [sorted([i,x,y] for (i,x),y in (counts+hist).items()),min(gaps,default=None)]

def verify(folder,limit,cache):
    d=folder/('columns-%d.json.xz'%limit)
    data=unpack(d)
    assert data['limit']==limit and limit in (3,4)
    C.check_orbits([key for key,z in data['columns']],limit)
    wanted=central.check()
    p=data['primes']
    known=ec_proofs.proven(p)
    assert all(q in known for q in wanted)
    print('Prime proofs',len(p),Counter(y[1]for y in p),flush=True)
    if cache:cache.mkdir(parents=True,exist_ok=True)
    stamp=digest(b''.join((HERE/n).read_bytes()for n in ['verify.py','central.py','check_axes.py','ec_proofs.py']))
    # Verify all prime certificates afresh. For a cached batch we therefore
    # only need its own proof rows and the code once membership is checked.
    counts=Counter();least=None
    done=reuse=0
    for j in range(0,len(data['columns']),40):
        batch=data['columns'][j:j+40]
        need={q for k,row in batch if type(row) is list and len(row)==2 for q,e in row[0]}
        need.update(row[1]for k,row in batch if type(row)is list and len(row)==3)
        assert need<=known
        key=digest(stamp.encode()+pack(batch))
        f=cache/(key+'.ok') if cache else None
        if f and f.exists():
            h,rec=f.read_bytes().split(b'\n',1)
            assert h.decode()==digest(key.encode()+rec)
            stats,gap=json.loads(rec);reuse+=1
        else:
            stats,gap=combine(batch,known)
            if f:
                rec=pack([stats,gap])
                tmp=f.with_suffix('.new')
                tmp.write_bytes(digest(key.encode()+rec).encode()+b'\n'+rec)
                tmp.replace(f)
        for m,name,t in stats:counts[(m,name)]+=t
        if gap is not None:least=gap if least is None else min(least,gap)
        done+=len(batch)
        if done%800==0:print('Verified',done,flush=True)
    for i in range(1,limit+1):
        print('Cost',i,sorted((tag,t)for (m,tag),t in counts.items()if m==i))
    assert 1+sum(v for (m,t),v in counts.items() if t in ('divisor','inert','residue','multiple'))==done
    assert least and least>0
    print('Checked',done,'classes, including the central case. Least positive trace gap',least)
    print('Reused',reuse,'batches. At least',limit+1,'equal opposite pairs are necessary.')
    return counts

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--data',type=Path,default=HERE)
    p.add_argument('--cache',type=Path)
    p.add_argument('--limit',default=4,type=int,choices=[3,4])
    a=p.parse_args()
    verify(a.data,a.limit,a.cache)
