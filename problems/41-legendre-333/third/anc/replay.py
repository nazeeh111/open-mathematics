"""Check the 30,135 mixed inputs against the certificate and list the survivors."""
from concurrent.futures import ProcessPoolExecutor
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,subprocess,json
import descent as d
from cosines import table
import local_tests
import lift
ROOT=Path(__file__).resolve().parent
def digest(x):return sha256(x).hexdigest()
def pack(x):return (json.dumps(x,separators=(',',':'))+'\n').encode()
def census(folder):
    with TemporaryDirectory()as u:
        exe=lift.compile_one(Path(u),'census')
        v=subprocess.check_output([exe],input=(' '.join(map(str,table()))+'\n').encode()).decode().splitlines()
    assert [x for x in v if x.startswith('counts')]==[
        'counts 1 144288000 12024000 15317','counts 2 133630746 11135906 14818']
    rows=[list(map(int,x.split()))for x in v if not x.startswith('counts')]
    assert len(rows)==len({tuple(x)for x in rows})==30135
    assert sorted(rows)==sorted(x for x,f in d.data(folder,'inputs'))
    print('Both censuses agree',len(rows),flush=True)

def one(args):
    block,key,cache=args
    f=cache/(key+'.json') if cache else None
    if f and f.exists():
        flag,raw=f.read_bytes().split(b'\n',1)
        assert flag.decode()==digest(key.encode()+raw)
        return json.loads(raw)
    sums=Counter();items=[]
    for row in block:
        try:counts,out=d.process(*row)
        except Exception as e:raise ValueError(('mixed input',row[0])) from e
        sums.update(counts)
        items.extend(out)
    if f:
        raw=pack([sums,items])
        tmp=f.with_suffix('.new')
        tmp.write_bytes(digest(key.encode()+raw).encode()+b'\n'+raw)
        tmp.replace(f)
    return sums,items

def run(rows,cache,workers):
    stamp=b''.join((ROOT/s).read_bytes()for s in
         ('periods.py','symbols.py','traceforms.py','descent.py','replay.py'))
    tasks=[]
    for i in range(0,len(rows),160):
        v=rows[i:i+160]
        tasks.append((v,digest(stamp+pack(v)),cache))
    print('Blocks',len(tasks),flush=True)
    total=Counter();out=[]
    with ProcessPoolExecutor(max_workers=workers)as pool:
        for j,(s,b)in enumerate(pool.map(one,tasks),1):
            total.update(s);out+=b
            if j%10==0:print('Checked',j,'pairs',len(out),flush=True)
    print('Descent',total,flush=True)
    assert [total[s]for s in ('negative','valuation','exceptional','norms','trace 24','trace 48','trace 84',
        'lattices','local','center','pairs')]==[5,19700,3,22531,5468,10886,5404,768,5,622,308]
    assert len({r[0]for r in out})==300
    print('Mixed pairs',len(out),digest(pack(out)),flush=True)
    return out

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--data',type=Path,default=ROOT)
    p.add_argument('--cache',type=Path)
    p.add_argument('--workers',type=int,default=1)
    p.add_argument('--stage',choices=('inputs','arithmetic','all'),default='all')
    p.add_argument('--output',type=Path)
    a=p.parse_args()
    assert a.workers>0
    if a.cache:a.cache.mkdir(exist_ok=True,parents=True)
    if a.stage in ('all','inputs'):
        local_tests.check()
        census(a.data)
        d.primes(a.data)
    if a.stage!='inputs':
        result=run(d.records(a.data),a.cache,a.workers)
        if a.output:a.output.write_bytes(pack(result))
if __name__=='__main__':main()
