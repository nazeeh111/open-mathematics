"""Independently reconstruct every positive or deferred length-146 GPU fiber."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
from random import Random
import sys
from tempfile import NamedTemporaryFile
from review146 import LAST, crt_inverse_maps, decode, encode, native_check, read_table, reference_fiber, rotate
from signs_mod8 import classify
from fold_signs import decide
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"lean"))
from replay_odd_signs import generate

HERE=Path(__file__).resolve().parent


def store_record(path,result):
    with NamedTemporaryFile(mode='w',dir=path.parent,prefix=path.name+'.',delete=False) as tmp:
        tmp.write(json.dumps(result,sort_keys=True)+'\n')
    Path(tmp.name).replace(path)


@lru_cache(maxsize=None)
def independent_sign_proof(a,b):
    return generate(146,a,b)[0]


def verify_candidate(orbit,dimension,count,rows,maps,binary,table):
    assert 0<=orbit<=LAST and 0<=dimension<=36
    d,iv=decode(orbit,rows)
    e=rotate(iv,72)
    ordered=set(); kept=0
    for fd in sorted({d,e}):
        (ok,dim),hits=reference_fiber(fd,Random(0x146+orbit))
        assert ok and dim==dimension and encode(fd,maps)==(orbit if fd==d else -orbit)
        if fd==d:kept=len(hits)
        ordered.update(hits)
    if count!=2**32-1:
        assert count==kept and kept>0
    assert len(ordered)==(1 if orbit==0 else 2)*kept
    assert {(s,t) for _,s,t in ordered}=={(t,s) for _,s,t in ordered}
    if binary is not None:
        counts={'inconsistent':0,'affine':1,'lifted':1<<dimension,'hits':kept,'expanded':len(ordered)-kept}
        expected=(counts,{dimension:1},ordered,[(d%(1<<36),True,dimension)])
        native_check(binary,table,orbit,orbit+1,expected,True)
    signs=[];positive=[]
    for seed,s,t in sorted(ordered):
        kind,extra=classify(146,s,t,12)
        proof=independent_sign_proof(*sorted((s,t)))
        alternate='cert-'+proof
        if proof=='witness' or kind not in ('parity','mod8','exact'):
            alternate,_,xy=decide(73,seed,s,t,walsh=True)
            if xy is not None:
                a,b=([1-2*(bits>>i&1) for i in range(146)] for bits in xy)
                assert len(a)==len(b)==146 and all(sum(a[i]*a[i+j]+b[i]*b[i+j] for i in range(146-j))==0 for j in range(1,146))
                assert kind in ('unknown','signs') and proof=='witness'
                positive.append([a,b]);kind='sat'
            else:
                assert proof in ('parity','mod8','exact')
                kind=alternate
        assert proof in ('parity','mod8','exact','witness')
        signs.append([seed,hex(s),hex(t),kind,alternate])
    return {'orbit':orbit,'dimension':dimension,'reported_count':count,'kept':kept,'signs':signs,'witnesses':positive}


def verify_shards(logs,table,binary,cache):
    rows=read_table(table);maps=crt_inverse_maps(rows)
    cache.mkdir(parents=True,exist_ok=True)
    inputs={}
    for log in sorted(logs):
        text=log.read_text().splitlines()
        if not text or not text[-1].startswith('summary '):continue
        tag,lo,hi=text[0].split();assert tag=='range';lo,hi=int(lo),int(hi)
        for line in text[1:]:
            tag,*values=line.split()
            if tag not in ('candidate','fallback'):continue
            index,dim,num=map(int,values);assert lo<=index<hi and index not in inputs
            assert (tag=='fallback')==(num==2**32-1)
            inputs[index]=(dim,num)
    summary=Counter();witnesses=0
    for orbit,(dim,count) in sorted(inputs.items()):
        path=cache/f'{orbit:011}.json'
        if not path.exists():
            result=verify_candidate(orbit,dim,count,rows,maps,binary,table)
            store_record(path,result)
        else:
            result=json.loads(path.read_text())
            assert (result['orbit'],result['dimension'],result['reported_count'])==(orbit,dim,count)
        summary.update(row[3] for row in result['signs'])
        if result['witnesses']:
            witnesses+=len(result['witnesses'])
            print('WITNESS',path,flush=True)
    print('fibers',len(inputs),'oriented signs',dict(summary),'witnesses',witnesses,flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('directory',type=Path)
    cli.add_argument('table',type=Path)
    cli.add_argument('cache',type=Path)
    cli.add_argument('--cpu',type=Path)
    args=cli.parse_args()
    verify_shards(args.directory.glob('*.log'),args.table.resolve(),
                  args.cpu.resolve() if args.cpu else None,args.cache)
