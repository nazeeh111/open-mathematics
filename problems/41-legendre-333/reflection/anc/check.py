"""End-to-end certificate check, including an independent binary sign lift."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os, subprocess, time
import inversion as inv
import quartic
from cosines import table
if not __debug__:raise RuntimeError('Enable assertions.')

HERE=Path(__file__).resolve().parent

def compile_one(path,name):
    exe=path/name
    src=HERE/(name+'.cpp')
    subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
    return exe

def verify_rows(path):
    # Independently generate every input using two blocks of nine positions.
    positive=inv.read_inputs()[0]
    expected=[' '.join(line.split()[:2]) for line in positive]
    raw=' '.join(map(str,table()))+'\n'
    data=subprocess.check_output([compile_one(path,'even')],input=raw,text=True)
    *rows,stats=data.splitlines()
    assert stats=='total 148413996 8245559 126360'
    assert len(set(rows))==126360 and sorted(rows)==sorted(expected)
    print(stats,flush=True)

def verify_lifts(path,report,cache,workers):
    exe=compile_one(path,'symmetric')
    identity=sha256((HERE/'symmetric.cpp').read_bytes()).digest()
    def one(block):
        raw=('\n'.join(block)+'\n').encode()
        name=sha256(identity+raw).hexdigest()+'.txt'
        dst=cache/name if cache else None
        if dst and dst.exists():
            h,res=dst.read_bytes().split(b'\n',1)
            assert h.decode()==sha256(raw+res).hexdigest()
        else:
            res=subprocess.check_output([exe],input=raw)
            if dst:
                tmp=dst.with_suffix('.temp')
                tmp.write_bytes(sha256(raw+res).hexdigest().encode()+b'\n'+res)
                tmp.replace(dst)
        rows=[list(map(int,s.split()))for s in res.splitlines()]
        assert len(rows)==len(block)
        for row,first in zip(rows,block):
            assert len(row)==7 and row[-1]==0 and row[0]==int(first.split()[0])
        return rows
    all_rows=[]
    blocks=[report[i:i+256]for i in range(0,len(report),256)]
    with ThreadPoolExecutor(max_workers=workers)as pool:
        for j,data in enumerate(pool.map(one,blocks)):
            all_rows.extend(data)
            if j%8==0:print('Sign lift',len(all_rows),time.ctime(),flush=True)
    assert len(all_rows)==len(set(r[0]for r in all_rows))==12227
    stats=[sum(v) for v in list(zip(*all_rows))[1:]]
    print('Symmetric lifts',len(all_rows),stats,flush=True)
    assert stats==[100822457,23626208,6213730,15519360,667991,0]
    return all_rows

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cache',type=Path)
    p.add_argument('--workers',type=int,default=1)
    p.add_argument('--only',choices=('columns','rows','arithmetic'))
    args=p.parse_args()
    if args.workers<1:p.error('Specify a positive integer')
    with TemporaryDirectory()as d:
        if args.only in (None,'columns'):quartic.check()
        if args.only in (None,'rows'):verify_rows(Path(d))
        if args.only in (None,'arithmetic'):
            cases=inv.run(args.cache,None,args.workers)
            if not args.only:verify_lifts(Path(d),cases,args.cache,args.workers)
if __name__=='__main__':main()
