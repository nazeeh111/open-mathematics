"""Deterministically pack and independently audit length-146 scan receipts."""
from collections import Counter
from contextlib import contextmanager
import argparse
import gzip
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import sys
import tarfile

from review146 import crt_inverse_maps, decode, encode, pair_from_selector, reverse, whole
from crt73 import ORBITS
from fold_signs import decide
from signs_mod8 import classify

HERE=Path(__file__).resolve().parent
CORE=('manifest.json','crt73.tsv','result.json','selectors.tsv')


def intervals(manifest):
    lo,end=manifest['interval']
    width=manifest['width']
    assert 0<=lo<end<=ORBITS and width>0
    while lo<end:
        hi=min(lo+width,end)
        yield lo,hi
        lo=hi


def basename(lo,hi):
    return f'{lo:011}-{hi:011}'


def files(manifest):
    yield from CORE
    for lo,hi in intervals(manifest):
        root=basename(lo,hi)
        yield root+'.json'
        yield root+'.txt'


def pack(run,output):
    m=json.loads((run/'manifest.json').read_text())
    tmp=output.with_suffix('.partial')
    with tmp.open('wb') as base,gzip.GzipFile(fileobj=base,mode='wb',mtime=0,filename='') as zipped:
        with tarfile.open(fileobj=zipped,mode='w|') as dst:
            for filename in files(m):
                src=run/filename
                member=tarfile.TarInfo(filename)
                member.size=src.stat().st_size
                with src.open('rb') as content:dst.addfile(member,content)
    tmp.replace(output)


@contextmanager
def records(path):
    if path.is_dir():
        yield lambda name:(path/name).read_bytes(),set(f.name for f in path.iterdir())
    else:
        with tarfile.open(path,'r:gz') as tar:
            members=tar.getmembers()
            assert all(m.isfile() and m.name==Path(m.name).name for m in members)
            names={m.name for m in members}
            assert len(names)==len(members)
            yield lambda name:tar.extractfile(name).read(),names


def audited(read,names,strict,partial,archived):
    manifest_data=read('manifest.json')
    m=json.loads(manifest_data)
    assert m['universe']==ORBITS
    if strict:assert m['interval']==[0,ORBITS]
    rows=[]
    table_data=read('crt73.tsv')
    assert sha256(table_data).hexdigest()==m['table_sha256']
    for line in table_data.splitlines():
        a,b,c,d=(int(v,16) for v in line.split())
        assert 0<=a<512 and 0<=c<512 and 0<=b<1<<64 and 0<=d<1<<64
        rows.append((a<<64|b,c<<64|d))
    assert len(rows)==2044
    rows=[rows[i:i+511] for i in range(0,2044,511)]
    coords=crt_inverse_maps(rows)
    if archived:assert names==set(files(m))
    if not partial:
        for name,hsh in m['source_sha256'].items():
            source=HERE/name
            if not source.exists():source=HERE.parent/name
            assert sha256(source.read_bytes()).hexdigest()==hsh,name
    full=(1<<146)-1
    totals=Counter();allrows={};numshards=0;signs=Counter()
    for lo,hi in intervals(m):
        stem=basename(lo,hi)
        if partial and stem+'.json' not in names:continue
        info=json.loads(read(stem+'.json'));raw=read(stem+'.txt')
        assert info['interval']==[lo,hi] and sha256(raw).hexdigest()==info['sha256']
        cols={};dims={};hits=[];positive=negative=0
        for line in raw.decode('ascii').splitlines():
            tag,*vals=line.split()
            if tag=='range':
                assert tag not in cols and list(map(int,vals))==[lo,hi];cols[tag]=hi-lo
            elif tag=='dimension':
                k,v=map(int,vals);assert str(k) not in dims and 0<=k<=36 and v>0;dims[str(k)]=v
            elif tag=='solution':
                seed=int(vals[0]);s,t=(int(x,16) for x in vals[1:])
                assert all(0<x<=full and x&1 and (x^reverse(x,146))==full for x in (s,t))
                d=(s>>73)^(s&((1<<73)-1))
                e=(t>>73)^(t&((1<<73)-1))
                j=encode(d,coords)
                assert 0<abs(j) and lo<=abs(j)<hi and encode(e,coords)==-j
                assert decode(j,rows)[0]==d and (d&((1<<36)-1))==seed
                assert pair_from_selector(s)==t and whole(s,t)==0
                if j>0:positive+=1
                else:negative+=1
                status,_=classify(146,s,t,12)
                if status not in ('parity','mod8','exact'):
                    status,_,_=decide(73,seed,s,t,walsh=True)
                assert status in ('parity','mod8','exact','regular','character-unsat','sat')
                assert (s,t) not in allrows
                allrows[s,t]=(seed,s,t,status);hits.append((s,t,status));signs[status]+=1
            else:
                assert tag not in cols and tag in ('inconsistent','affine','lifted','hits','expanded') and len(vals)==1
                cols[tag]=int(vals[0]);assert cols[tag]>=0
        assert cols==info['counts'] and dims==info['dims']
        assert cols['range']==cols['affine']+cols['inconsistent']==hi-lo
        assert sum(dims.values())==cols['affine'] and sum((1<<int(k))*v for k,v in dims.items())==cols['lifted']
        assert cols['hits']==positive==negative==cols['expanded']
        assert {(s,t) for s,t,_ in hits}=={(t,s) for s,t,_ in hits}
        assert dict(Counter(z for _,_,z in hits))==info['signs']
        totals.update(cols);numshards+=1
    result=dict(shards=numshards,counts=dict(totals),signs=dict(signs))
    if not partial:
        assert totals['range']==m['interval'][1]-m['interval'][0]
        summary=json.loads(read('result.json'))
        parsed=''.join(f'{seed}\t{s:#x}\t{t:#x}\t{state}\n' for seed,s,t,state in sorted(allrows.values())).encode()
        assert parsed==read('selectors.tsv')
        assert summary['complete_universe']==(m['interval']==[0,ORBITS]) and summary['shards']==numshards
        assert summary['counts']==dict(totals) and summary['sign_counts']==dict(signs) and summary['interval']==m['interval']
        assert summary['selectors_sha256']==sha256(parsed).hexdigest() and summary['manifest_sha256']==sha256(manifest_data).hexdigest()
        result.update(summary)
    return result


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Python assertions must be enabled')
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('path',type=Path)
    cli.add_argument('--pack',type=Path)
    cli.add_argument('--require-full',action='store_true')
    cli.add_argument('--partial',action='store_true')
    args=cli.parse_args()
    assert not (args.partial and args.pack)
    if args.pack:
        pack(args.path,args.pack)
    path=args.pack or args.path
    with records(path) as (read,names):
        result=audited(read,names,args.require_full,args.partial,not path.is_dir())
    print(json.dumps(result,sort_keys=True))
