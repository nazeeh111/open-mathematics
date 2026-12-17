"""Independently replay completed blocks. A receipt is valid only at these hashes."""
import sys, hashlib, subprocess as sp, concurrent.futures as fut
from pathlib import Path
from pool import HERE,getroot,compile_cpp,digest,write_atomic,batch
def check(root,lo,hi,workers,available=False):
    files=batch(root,lo,hi)
    ver=root/('replay-'+digest(HERE/'replay.cpp')[:16]);ver.mkdir(exist_ok=True)
    exe=compile_cpp(HERE/'replay.cpp',ver)
    def accept(p):
        dst=p.with_suffix('.words')
        if not dst.exists() and available:return None
        token=(digest(p)+' '+digest(dst)+' '+digest(exe)).encode()
        rec=ver/(p.stem+'.ok')
        if rec.exists() and rec.read_bytes().splitlines()[0]==token:
            return rec.read_bytes().splitlines()[1].decode()
        cmd=[exe,p,dst]
        z=sp.run(cmd,capture_output=True)
        if z.returncode:
            sys.stderr.write(p.name+' '+z.stderr.decode());raise ValueError('failed replay')
        counts=z.stdout.strip()
        if len(counts.split())!=5:raise ValueError('bad summary')
        write_atomic(rec,token+b'\n'+counts+b'\n')
        return counts.decode()
    sums={}
    with fut.ThreadPoolExecutor(max_workers=workers) as w:
        for p,summary in zip(files,w.map(accept,files)):
            if summary is None:continue
            print(p.stem,summary,flush=True)
            s=sums.setdefault(p.stem[:2],[0]*5)
            for i,x in enumerate(map(int,summary.split())):s[i]+=x
    print('order graphs pieces rooted oddSignings words')
    for n,row in sums.items():print(n,*row)
    return sums
if __name__=='__main__':
    check(getroot(sys.argv[1]),*map(int,sys.argv[2:5]),'--available' in sys.argv)
