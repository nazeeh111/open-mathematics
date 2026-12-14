"""Check the opposite enumeration against the first one, including exact outputs.

Each certified row in the opposite direction consists of (label, k, h), with
label taken from the second mask T, k=T/Q, h=S/P. Recompute ordinary products,
the full set of partners at each explicit second mask, and the exact ranges.
"""

if not __debug__:
    raise RuntimeError('verification requires Python assertions, run without -O')

import argparse
from collections import Counter,defaultdict
import gzip
from hashlib import sha256
import json
from pathlib import Path

from receipt_check import J,REG,exact,factor,gcd,mul,partners,reverse,regular_count
from transpose_run import HERE,filename,parse,sha


def collect(directory):
    jobs=[]
    binaries=set()
    src=sha(HERE/'transpose.cpp')
    for a in (3,4):
        for sw in (0,1):
            for j in range(256):
                block=json.loads(filename(directory,a,sw,j).read_bytes())
                assert block['pins'][0]==src
                binaries.add(block['pins'][1])
                jobs.append({key:block[key] for key in ('stats','rows')})
    assert len(binaries)==1
    return dict(binary=binaries.pop(),source=src,jobs=jobs)


def audit(cert,doc):
    jobs=doc['jobs']
    assert doc['source']==sha(HERE/'transpose.cpp') and len(bytes.fromhex(doc['binary']))==32
    assert len(jobs)==1024
    target={}
    raw=(cert/'signs.tsv').read_bytes()
    for line in raw.decode('ascii').splitlines():
        tag,s,t,status=line.split()
        a,b,u=map(int,tag)
        if a+b==4:
            assert u==2 and a!=2
            pair=int(s,16),int(t,16)
            assert pair not in target
            target[pair]=tag
    counts=json.loads((cert/'counts.json').read_bytes())
    assert counts['complete'] and sha256(raw).hexdigest()==counts['table_sha256']
    reached=Counter()
    explicit=defaultdict(set)
    totals={}
    for index,job in enumerate(jobs):
        a=3+(index//512)
        sw=(index//256)%2
        shard=index%256
        x,y=(4-a,a) if sw else (a,4-a)
        tag=f'{x}{y}2'
        p=factor(x,y,2);q=exact(J,p)
        data=job['stats']
        parse(data,a,sw,shard,job['rows'])
        acc=totals.setdefault(tag,Counter())
        for key,e in zip(('labels','projected','primitive_projection','regular_inputs','emitted'),
                         data[5:10]):
            acc[key]+=e
        for line in job['rows']:
            label,k,h=line.split()
            label=int(label);k,h=int(k,16),int(h,16)
            s,t=mul(h,p),mul(k,q)
            assert s^reverse(s)==t^reverse(t)==J and s&t&1
            assert ((t>>1)%(1<<40))==label
            assert h.bit_count()%2==k.bit_count()%2==1
            assert gcd(s,J)==p and t not in REG.values()
            assert mul(s,t)==mul(J,s&t) and mul(h,k)==s&t
            expected_tag=target.pop((s,t))
            assert expected_tag==tag
            reached[tag]+=1
            explicit[tag,t].add(s)
    assert not target
    for (tag,t),ss in explicit.items():
        a,b,u=map(int,tag)
        p=factor(a,b,u)
        # Even for an over-divisible T recover every coloring by ordinary
        # edges. Keep precisely the normalized partners with this first gcd.
        assert {s for s in partners(t) if gcd(s,J)==p}==ss
    for tag,data in totals.items():
        a,b,u=map(int,tag)
        assert data['labels']==1<<40
        assert data['regular_inputs']==int(max(a,b)==4)
        assert data['emitted']==reached[tag]
        # T=J/5 is skipped just once per fourth-power orientation.
        assert counts['counts'][tag]['regular']==regular_count(a,b,u,2)
    return dict(counts=totals,second_masks=len(explicit),table_sha256=sha256(raw).hexdigest())


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--cert',type=Path,default=HERE/'certified')
    cli.add_argument('--from-run',type=Path)
    cli.add_argument('--publish',action='store_true')
    opt=cli.parse_args()
    assert not opt.publish or opt.from_run
    stored=opt.cert/'transpose.json.gz'
    doc=collect(opt.from_run) if opt.from_run else json.loads(gzip.decompress(stored.read_bytes()))
    summary=audit(opt.cert,doc)
    body=json.dumps(doc,separators=(',',':'),sort_keys=True).encode()+b'\n'
    summary.update(source=doc['source'],binary=doc['binary'],transcript_sha256=sha256(body).hexdigest())
    out=json.dumps(summary,sort_keys=True,indent=2)+'\n'
    if opt.publish:
        stored.write_bytes(gzip.compress(body,mtime=0))
        (opt.cert/'transpose.json').write_text(out)
    elif opt.from_run:
        previous=json.loads(gzip.decompress(stored.read_bytes()))
        assert doc['jobs']==previous['jobs']
    else:
        assert (opt.cert/'transpose.json').read_text()==out
    print(out,end='')

if __name__=='__main__':main()
