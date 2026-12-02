"""Run, verify and resume the length-146 CRT orbit scan."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import fcntl
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import time
from crt73 import K,ORBITS,table,fold_at,product,remainder,star
from even_factors import factors_squarefree
from folded_lift import folded
from fold_signs import decide
from signs_mod8 import classify

HERE=Path(__file__).resolve().parent
WIDTH=1<<23
N=146
J=(1<<N)-1


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path,data):
    tmp=path.with_suffix('.tmp-json')
    tmp.write_text(json.dumps(data,sort_keys=True,indent=1)+'\n')
    tmp.replace(path)


def run(out,workers,begin,end,width):
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise RuntimeError("Run the certificate checks with Python assertions enabled")
    out.mkdir(exist_ok=True,parents=True)
    source=HERE/'folded73.cpp'
    binary=out/'folded73'
    tsv=out/'crt73.tsv'
    flags=['-std=c++17','-O3','-Wall','-Wextra','-Werror']
    if platform.machine() in ('arm64','aarch64'):flags+=['-march=armv8-a+crypto']
    cxx=os.getenv('CXX','c++')
    sources=[source,Path(__file__),HERE/'crt73.py',HERE/'check73.py',HERE/'small_controls.py']
    for name in ('folded_lift','golay_support','even_factors','fold_signs','signs_mod8','sign_lift',
                 'search4p','search116'):
        sources.append(HERE.parent/(name+'.py'))
    meta={'interval':[begin,end],'width':width,'universe':ORBITS,'compiler':subprocess.check_output([cxx,'--version'],text=True).splitlines()[0],
          'flags':flags,'source_sha256':{x.name:digest(x) for x in sources}}
    manifest=out/'manifest.json'
    if not manifest.exists():
        subprocess.run([cxx,*flags,str(source),'-o',str(binary)],check=True)
        subprocess.run([sys.executable,str(HERE/'crt73.py'),str(tsv)],check=True)
        subprocess.run([sys.executable,str(HERE/'check73.py'),str(binary),str(tsv)],check=True)
        subprocess.run([sys.executable,str(HERE/'small_controls.py')],check=True)
        meta.update(binary_sha256=digest(binary),table_sha256=digest(tsv))
        save(manifest,meta)
    else:
        meta.update(binary_sha256=digest(binary),table_sha256=digest(tsv))
        assert meta==json.loads(manifest.read_text()),'run provenance mismatch'
    tables=table()
    factors=[f for f in sorted(factors_squarefree((1<<73)-1)) if f<star(f,10)]
    logs=[{remainder(d,f):(a if a<=255 else a-511) for a,(d,iv) in enumerate(row)} for f,row in zip(factors,tables)]
    def audit(path,lo,hi):
        c={};dims={};hits=[]
        for line in path.read_text().splitlines():
            tag,*v=line.split()
            if tag=='range':
                assert list(map(int,v))==[lo,hi] and 'range' not in c
                c['range']=hi-lo
            elif tag=='dimension':
                i,num=map(int,v);assert i not in dims and 0<=i<=36 and num>0;dims[i]=num
            elif tag=='solution':
                seed=int(v[0]);assert 0<=seed<(1<<36);s,t=[int(x,16) for x in v[1:]]
                assert all(0<m<=J and m&1 and m^star(m,N)==J for m in (s,t))
                assert product(s,t)^product(J,s&t)==1<<(N-1)
                d=folded(73,seed)
                assert (s>>73)^(s&((1<<73)-1))==d
                j=sum(511**i * logs[i][remainder(d,f)] for i,f in enumerate(factors))
                assert lo<=abs(j)<hi and fold_at(j,tables)[0]==d
                status,extra=classify(N,s,t,12)
                if status not in ('parity','mod8','exact'):
                    status,_,rows=decide(73,seed,s,t,walsh=True)
                    if rows:
                        print('WITNESS',rows,flush=True)
                        save(out/f'witness-{seed}-{s:x}.json',{'rows':list(rows),'n':N})
                hits.append((seed,s,t,status))
            else:
                assert tag in ('inconsistent','affine','lifted','hits','expanded') and tag not in c
                c[tag]=int(v[0]);assert c[tag]>=0
        assert c['range']==c['inconsistent']+c['affine']==hi-lo
        assert c['affine']==sum(dims.values()) and c['lifted']==sum(n*(1<<i) for i,n in dims.items())
        assert 2*c['hits']==len(hits)==c['hits']+c['expanded']==len(set(hits))
        assert {(s,t) for _,s,t,_ in hits}=={(t,s) for _,s,t,_ in hits}
        return {'interval':[lo,hi],'counts':c,'dims':dims,'signs':dict(Counter(rec[3] for rec in hits)),'sha256':digest(path)},hits

    def piece(lo):
        hi=min(lo+width,end)
        log=out/f'{lo:011}-{hi:011}.txt'
        receipt=log.with_suffix('.json')
        if not receipt.exists():
            tmp=log.with_suffix('.partial')
            with tmp.open('w') as f:
                subprocess.run([str(binary),str(tsv),str(lo),str(hi),'--emit'],stdout=f,check=True)
            result,hits=audit(tmp,lo,hi)
            tmp.replace(log);save(receipt,result)
        else:
            result,hits=audit(log,lo,hi)
            assert json.loads(receipt.read_text())==json.loads(json.dumps(result))
        return result,hits

    totals=Counter();signs=Counter();records=set();done=0;started=time.monotonic()
    starts=range(begin,end,width)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures=[pool.submit(piece,lo) for lo in starts]
        for f in as_completed(futures):
            res,hits=f.result();totals.update(res['counts']);signs.update(res['signs'])
            for h in hits:
                assert h not in records
                records.add(h)
            done+=1
            if done%32==0 or done==len(starts):
                print(done,'/',len(starts),dict(totals),'seconds',round(time.monotonic()-started),flush=True)
    assert totals['range']==end-begin
    archive=out/'selectors.tsv'
    archive.write_text(''.join(f'{seed}\t{s:#x}\t{t:#x}\t{state}\n' for seed,s,t,state in sorted(records)))
    save(out/'result.json',{'complete_universe':(begin,end)==(0,ORBITS),'interval':[begin,end],
            'shards':done,'counts':totals,'sign_counts':signs,'selectors_sha256':digest(archive),'manifest_sha256':digest(manifest)})


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('output',type=Path)
    cli.add_argument('--workers',type=int,default=4)
    cli.add_argument('--begin',type=int,default=0)
    cli.add_argument('--end',type=int,default=ORBITS)
    cli.add_argument('--width',type=int,default=WIDTH)
    a=cli.parse_args()
    assert 0<=a.begin<a.end<=ORBITS and min(a.width,a.workers)>0
    a.output.mkdir(parents=True,exist_ok=True)
    with (a.output/'run.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        run(a.output.resolve(),a.workers,a.begin,a.end,a.width)
