"""Replay one range of displacements, testing one representative per reciprocal pair."""
from argparse import ArgumentParser
from collections import Counter
import hashlib
import fcntl
import json
from pathlib import Path
import subprocess
import tempfile
from antipodal_trace import two_count
from two_antipodal_mismatches import prepare,candidate_masks
from golay_support import product,star
from fold_signs import decide
from search4p import verify


def run(m,begin,end,exe):
    if not (1<=begin<=end<=m//2+1):
        raise ValueError('require [begin,end) inside displacements 1 through floor(m/2)')
    factors=prepare(m)
    n=2*m
    mask=(1<<m)-1
    h=m//2
    counts=Counter()
    digest=hashlib.sha256()
    witnesses=[]
    scratch=Path(__file__).resolve().parent/'.fold-run'
    scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='two-mismatch-',dir=scratch,ignore_cleanup_errors=True) as tmp:
        input_file=Path(tmp)/'folds'
        with input_file.open('w') as out:
            for j in range(begin,end):
                both=0; half=0
                difference=(1<<((h+j)%m)) | (1<<((h-j)%m))
                for d in candidate_masks(m,j,factors):
                    both+=1
                    if d<(d^difference):
                        half+=1;out.write(f'{d:x}\n')
                assert half*2==both==two_count(m,j)
                counts['displacements']+=1
                counts['ordered_folds']+=both
        hits=Path(tmp)/'hits'
        log=Path(tmp)/'log'
        with input_file.open('rb') as inp,log.open('wb') as err,hits.open('wb') as out:
            subprocess.run([str(exe.resolve()),str(m)],stdin=inp,stderr=err,stdout=out,check=True)
        with input_file.open('rb') as lines,log.open() as results:
            for raw in lines:
                v=results.readline().split()
                assert len(v)==4
                d=int(raw,16); assert int(v[0],16)==d
                status=v[1];rank,dim=map(int,v[2:])
                assert rank+dim==h and status in ('consistent','inconsistent')
                digest.update(raw)
                counts[status]+=1
                if status=='consistent':counts['cubic_assignments']+=1<<dim
            assert not results.readline()
        for raw in hits.read_text().splitlines():
            d,s,t=(int(x,16) for x in raw.split())
            assert s&1 and t&1 and s^star(s,n)==(1<<n)-1 and t^star(t,n)==(1<<n)-1
            assert d==(s^(s>>m))&mask
            assert product(s,t)==product((1<<n)-1,s&t)^(1<<(n-1))
            counts['ordinary_pairs']+=1
            status,_,point=decide(m,d&((1<<h)-1),s,t,walsh=True)
            counts[status]+=1
            if point is not None:
                rows=[[(1-2*((x>>i)&1)) for i in range(n)] for x in point]
                verify(rows);witnesses.append(rows)
    return dict(half=m,begin=begin,end=end,counts=dict(sorted(counts.items())),
                ordered_input_sha256=digest.hexdigest(),witnesses=witnesses)


def run_cached(m,begin,end,binary,cache):
    # A checksum and a byte-level key bind each completed range to its tools.
    root=Path(__file__).resolve().parent
    stamp=hashlib.sha256()
    for path in [Path(__file__),binary,root/'two_antipodal_mismatches.py',
                 root/'antipodal_trace.py',root/'golay_support.py',root/'even_factors.py',
                 root/'fold_signs.py',root/'search4p.py']:
        stamp.update(hashlib.sha256(path.read_bytes()).digest())
    stamp.update(f'{m}/{begin}/{end}'.encode())
    cache.mkdir(parents=True,exist_ok=True)
    prefix=cache/stamp.hexdigest()
    result=prefix.with_suffix('.json')
    with prefix.with_suffix('.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        if result.exists():
            note=json.loads(result.read_text())
            raw=note['response']
            if hashlib.sha256(raw.encode()).hexdigest()!=note['sha256']:
                raise ValueError('cached range checksum changed')
            return json.loads(raw)
        data=run(m,begin,end,binary)
        raw=json.dumps(data)
        tmp=prefix.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(response=raw,sha256=hashlib.sha256(raw.encode()).hexdigest())))
        tmp.replace(result)
        return data


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('half',type=int);p.add_argument('binary',type=Path)
    p.add_argument('--begin',type=int,default=1);p.add_argument('--end',type=int)
    p.add_argument('--fresh',action='store_true',help='check from scratch without reading a prior range receipt')
    a=p.parse_args()
    params=(a.half,a.begin,a.end or a.half//2+1,a.binary)
    cache=Path(__file__).resolve().parent/'.fold-run'/'two-mismatch-cache'
    data=run(*params) if a.fresh else run_cached(*params,cache)
    print(json.dumps(data),flush=True)
