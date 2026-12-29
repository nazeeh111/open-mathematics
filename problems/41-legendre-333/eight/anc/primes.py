"""Check the prime factors by Lucas certificates with backward indices only."""
from pathlib import Path
from hashlib import sha256
from arithmetic import small_primes,lucas,require
from concurrent.futures import ProcessPoolExecutor,wait,FIRST_COMPLETED
from math import prod
import lzma,time
def check(rows):
    for p,a,v in rows:lucas(p,a,v)
    return len(rows)

def verify(paths,workers=1,cache=None):
    ps=small_primes()
    h=sha256()
    for p in [Path(__file__),Path(__file__).with_name('arithmetic.py')]:h.update(p.read_bytes())
    with ProcessPoolExecutor(max_workers=workers)as pool:
        for stage,path in enumerate(paths):
            h.update(sha256(path.read_bytes()).digest())
            hint=h.digest()
            stamp=cache/(path.name+'.ok') if cache else None
            reuse=stamp is not None and stamp.exists() and stamp.read_bytes()==hint
            previous=1
            start=len(ps)
            done=0
            todo=set();buf=[]
            def collect():
                nonlocal done,todo
                ready,todo=wait(todo,return_when=FIRST_COMPLETED)
                for f in ready:done+=f.result()
            with lzma.open(path,'rt',encoding='ascii')as fp:
                for line in fp:
                    a,*idx=map(int,line.split())
                    require(idx and min(idx)>=0 and max(idx)<len(ps),'prime index')
                    v=[ps[j]for j in idx]
                    p=prod(v)+1
                    require(p>previous and p>100000,'primes increase within part')
                    ps.append(p);previous=p
                    if not reuse:
                        buf.append((p,a,v))
                        if len(buf)==2048:
                            todo.add(pool.submit(check,buf))
                            buf=[]
                            if len(todo)>=workers*3:collect()
                    if (len(ps)-start)%200000==0:print('progress',stage,len(ps)-start,done,time.ctime(),flush=True)
            if not reuse:
                if buf:todo.add(pool.submit(check,buf))
                while todo:collect()
                require(done==len(ps)-start and done>0,'prime count')
                if stamp is not None:stamp.write_bytes(hint)
            print('verified' if not reuse else 'cached',stage,path,len(ps)-start,len(ps),time.ctime(),flush=True)
    return ps
