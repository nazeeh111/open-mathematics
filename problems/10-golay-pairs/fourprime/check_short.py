"""Validate the 2p inputs of the 4p exclusion, plus four Lean receipt bindings.

This reads native transcripts. To repeat their computation, run short.py.
Verify proof objects by rebuilding with lean/verify_selector_table.py.
"""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path
from short import ROOT, chunks, read, digest, lag

if not __debug__:
    raise RuntimeError("verification requires assertions")

HERE=Path(__file__).resolve().parent
CERT=HERE/'certified'


def receipt(n):
    raw=(CERT/f'signs-{n}.tsv').read_bytes()
    record=json.loads((CERT/f'lean-{n}.json').read_bytes())
    assert n==record['length'] and record['table']==sha256(raw).hexdigest()
    assert record['generator']==digest(ROOT/'lean'/'verify_selector_table.py')
    lines=raw.splitlines(keepends=True)
    assert sum(record['methods'].values())==record['entries']==len(lines)
    for name,h in record['dependencies'].items():
        if name.endswith('.lean'):
            assert digest(ROOT/'lean'/name)==h
    start=0
    for unit in record['units']:
        data=b''.join(lines[start:start+unit['rows']])
        assert 0<unit['rows']<=32
        assert unit['table']==sha256(data).hexdigest()
        assert unit['name']==f'Signs{n}_'+unit['table'][:24]
        start+=unit['rows']
    assert start==len(lines)
    assert record['aggregate']['name']==f'SignTable{n}'
    for entry in record['units']+[record['aggregate']]:
        assert entry['axioms']==("'"+entry['name']+
             ".result' depends on axioms: [propext, Classical.choice, Quot.sound]")
    print(n,len(lines),'rows bound to',len(record['units']),'Lean batches')


def replay(n,work,publish):
    p=n//2
    name=CERT/f'short-{n}.json.gz'
    if work is not None:
        source,binary=(work/'inputs').read_text().split()
        assert source==digest(ROOT/'folded_cyclic.cpp') and len(binary)==64
        files=[(work/f'{n}-{a:010}.txt').read_text() for _,a,_ in chunks(p)]
        if not publish:
            assert files==json.loads(gzip.decompress(name.read_bytes()))
    else:
        files=json.loads(gzip.decompress(name.read_bytes()))
    counts=Counter()
    results=[]
    cursor=0
    assert len(files)==len(list(chunks(p)))
    for key,raw in zip(chunks(p),files):
        assert cursor==key[1]
        cursor=key[2]
        c,r=read(key,raw.encode('ascii'))
        counts.update(c)
        results.extend(r)
    assert counts['folds']==cursor==1<<(p//2)
    assert counts['noninvertible']==1
    assert counts['orbit_skipped']==(1<<(p//2-1))-1
    assert len(results)==len(set(results))
    results.sort()
    prior=(ROOT/'certificates'/f'{n}-selectors.tsv').read_bytes()
    assert prior==''.join(f'{a}\t{b:#x}\t{c:#x}\n' for a,b,c in results).encode()
    signs=(CERT/f'signs-{n}.tsv').read_text().splitlines()
    proofs=(CERT/f'lags-{n}.jsonl').read_text().splitlines()
    assert len(signs)==len(proofs)==len(results)
    methods=Counter()
    for (seed,s,t),line,proof in zip(results,signs,proofs):
        a,b,c,kind=line.split('\t')
        assert (a,b,c)==(str(seed),hex(s),hex(t))
        lag.check(n,s,t,kind,json.loads(proof))
        methods[kind]+=1
        if kind=='exact':
            assert ((1<<(p-1))-1)|(1<<p) in (s,t)
    report=json.loads((CERT/f'counts-{n}.json').read_text())
    binary_hash=report.pop('binary')
    assert len(binary_hash)==64 and int(binary_hash,16)>0
    # Compiled binaries can differ across machines.
    if publish:
        assert binary_hash==binary
    assert report==dict(counts,length=n,source=digest(ROOT/'folded_cyclic.cpp'),
                        table=sha256(prior).hexdigest(),signs=dict(methods))
    if publish:
        data=json.dumps(files,separators=(',',':')).encode('ascii')
        name.write_bytes(gzip.compress(data,mtime=0))
    print(n,cursor,len(results),dict(methods))


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--raw',type=Path)
    ap.add_argument('--publish',action='store_true')
    args=ap.parse_args()
    if args.publish and not args.raw:
        ap.error('--publish requires --raw')
    for n in (106,122):
        replay(n,args.raw,args.publish)
    for n in (106,122,212,244):
        receipt(n)
