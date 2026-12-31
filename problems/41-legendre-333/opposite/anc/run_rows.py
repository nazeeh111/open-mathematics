"""Check both enumerations of the twelve length-111 cases, with optional restart files."""
from pathlib import Path
from collections import Counter
from tempfile import TemporaryDirectory
from hashlib import sha256
import argparse,subprocess,json,lzma,os
import central4
if not __debug__:raise RuntimeError('Enable assertions.')
HERE=Path(__file__).resolve().parent

def load(path):
    rows=path.read_text().splitlines()
    assert int(rows[0])==len(rows)-1==12
    keys=[int(s.split()[0])for s in rows[1:]]
    assert len(set(keys))==len(keys)
    return keys

def build(name,d):
    src=HERE/(name+'.cpp')
    dst=d/name
    subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',str(src),'-o',str(dst)],check=True)
    return dst

def records(raw,keys,i,short):
    assert len(raw)==len(keys)
    out=[]
    for k,line in zip(keys,raw):
        z=list(map(int,line.split()))
        assert z[:2]==[i,k] and len(z)==(8 if short else 11)
        if not short:z=z[:3]+z[6:]
        assert z[2]==531441 and not z[-1] and all(v>=0 for v in z)
        out.append(z)
    return out

def read(file,stamp):
    if not file or not file.exists():return []
    out=[]
    for line in file.read_bytes().splitlines():
        check,row=line.split(b' ',1)
        assert check.decode()==sha256(stamp+row).hexdigest()
        out.append(json.loads(row))
    return out

def verify_one(name,d,cache,expected,start,stop,keys,path):
    stamp=sha256((HERE/(name+'.cpp')).read_bytes()+path.read_bytes()).digest()
    file=cache/(name+'-'+stamp.hex()[:16]+'.txt') if cache else None
    prior={}
    for i,h in read(file,stamp):
        assert i not in prior and 0<=i<729 and expected[i]==h
        prior[i]=h
    todo=[i for i in range(start,stop)if i not in prior]
    print(name,'requested',stop-start,'new blocks',len(todo),flush=True)
    if not todo:return
    exe=build(name,d)
    while todo:
        first=todo[0];j=1
        while j<len(todo) and todo[j]==first+j:j+=1
        ids,todo=todo[:j],todo[j:]
        with path.open('rb')as data,subprocess.Popen([str(exe),str(first),str(first+j)],stdin=data,stdout=subprocess.PIPE)as p:
            try:
                for i in ids:
                    raw=[p.stdout.readline() for _ in keys]
                    z=records(raw,keys,i,name=='contrast')
                    assert z==expected[i],(name,i,z,expected[i])
                    if file:
                        row=json.dumps([i,z],separators=(',',':')).encode()
                        with file.open('ab')as f:f.write(sha256(stamp+row).hexdigest().encode()+b' '+row+b'\n')
                    if i%50==49 or i==stop-1:print(name,'through',i+1,flush=True)
                assert not p.stdout.read() and p.wait()==0
            except BaseException:
                if p.poll() is None:p.terminate()
                raise

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cache',type=Path)
    p.add_argument('--start',default=0,type=int)
    p.add_argument('--stop',default=729,type=int)
    p.add_argument('--program',choices=['ternary','contrast','both'],default='both')
    a=p.parse_args()
    assert 0<=a.start<a.stop<=729
    if a.cache:a.cache.mkdir(parents=True,exist_ok=True)
    file=HERE/'rows.in'
    keys=load(file)
    central4.verify()
    expected=json.loads(lzma.decompress((HERE/'counts.json.xz').read_bytes()))
    assert len(expected)==729
    with TemporaryDirectory()as d:
        for name in ['ternary','contrast']:
            if a.program in ('both',name):
                verify_one(name,Path(d),a.cache,expected,a.start,a.stop,keys,file)
    totals=[[sum(block[j][i] for block in expected[a.start:a.stop]) for i in range(2,8)]for j in range(len(keys))]
    for k,rec in zip(keys,totals):
        assert rec[0]==(a.stop-a.start)*531441 and rec[-1]==0
        print(k,*rec)
    print('Verified blocks',a.start,'through',a.stop-1,'in',a.program)
    if a.start==0 and a.stop==729 and a.program=='both':
        print('Zero projected cost for the two odd parts excluded through four unequal pairs.')

if __name__=='__main__':main()
