"""Third traversal of every first mask. Only ordinary distances are used.

Use --raw DIR --binary FILE for a fresh computation or to resume a run.
Use --publish on the original run to produce the deterministic archive.
Without arguments this only verifies the archived data and linkage.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
from pathlib import Path
import gzip
import json
import subprocess
from scan import chunks, digest, location, parse
from replay import HERE, main_mask, masks, ones

if not __debug__:
    raise RuntimeError("run with assertions enabled")

PRIMES=(5,13,29,37,41,53,61)
CERT=HERE/'certified'


def decode(text,key):
    lines=text.splitlines()
    assert len(lines)>0
    end=lines.pop().split()
    p,a,b=key
    assert len(end)==7 and end[0]=='totals'
    assert tuple(map(int,end[1:4]))==key
    data=[]
    for s in lines:
        name,x=s.split()
        label,value=int(name),int(x,16)
        assert a<=label<b and 0<=value<(1<<(2*p)) and value%2==0
        data.append((label,value))
    assert len(data)==len(set(data))
    counts=Counter(i for i,v in data)
    assert all(c&(c-1)==0 for c in counts.values())
    assert (len(counts),len(data),max((c.bit_length()-1 for c in counts.values()),default=0))==tuple(map(int,end[4:]))
    return set(data)


def extra41():
    # Compare against the full archive by first mask, without using Q.
    pairs=set()
    for line in (HERE.parent/'length164'/'certified'/'signs.tsv').read_text().splitlines():
        _,s,t,_=line.split()
        s,t=int(s,16),int(t,16)
        for x,y in [(s,t),(t,s)]:
            v=(x^(ones(164)//5))>>1 & ones(20)
            if v!=0 and x==main_mask(41,v):
                pairs.add((v,(y&ones(82))^ones(82)))
    assert len(pairs)==694
    return pairs


def run(args):
    project=HERE/'incidence.cpp'
    target=CERT/'ordinary.json.gz'
    keys=[key for p in PRIMES for key in chunks(p)]
    if args.raw:
        d=args.raw
        d.mkdir(parents=True,exist_ok=True)
        path=d/'inputs'
        if args.binary:
            exe=args.binary.resolve()
            header=[digest(project),digest(exe)]
            if not path.exists():
                assert not any(d.iterdir())
                path.write_text(json.dumps(header)+'\n')
            assert json.loads(path.read_bytes())==header
        stored=json.loads(path.read_bytes())
        assert stored[0]==digest(project) and len(stored)==2

        def job(key):
            name=location(d,key)
            if not name.is_file():
                assert args.binary
                buf=subprocess.check_output([str(exe),*map(str,key)])
                got=decode(buf.decode('ascii'),key)
                new=name.with_suffix('.tmp')
                new.write_bytes(buf)
                new.replace(name)
                print(key,len(got),flush=True)
            return name.read_text()

        with ThreadPoolExecutor(args.jobs) as pool:
            files=list(pool.map(job,keys))
        if args.binary:
            assert header==[digest(project),digest(exe)]
        if not args.publish:
            assert files==json.loads(gzip.decompress(target.read_bytes()))['files']
    else:
        obj=json.loads(gzip.decompress(target.read_bytes()))
        files=obj['files']
        stored=obj['inputs']
    assert stored[0]==digest(project) and len(stored[1])==64 and int(stored[1],16)>0
    assert len(files)==len(keys)==277
    total={}
    for p in PRIMES:
        main=json.loads(gzip.decompress((CERT/f'passes-{p}.json.gz').read_bytes()))['solve']
        subset=[(k,s) for k,s in zip(keys,files) if k[0]==p]
        assert len(main['files'])==len(subset)
        rows=set()
        pos=1
        for (key,raw),primary in zip(subset,main['files']):
            assert key[1]==pos
            pos=key[2]
            got=decode(raw,key)
            first=set(parse(primary.encode(),key,'solve')[1])
            if p==41:
                assert first<=got==extra41()
            else:
                assert first==got
            for v,x in got:
                masks(p,v,x,'solve')
            assert not rows&got
            rows.update(got)
        assert pos==1<<(p//2)
        size=len({a for a,b in rows})
        total[str(p)]=[pos-1,size,len(rows)]
        print('verified',p,*total[str(p)],flush=True)
    if args.publish:
        msg=json.dumps(dict(files=files,inputs=stored,summary=total),
                       sort_keys=True,separators=(',',':')).encode()
        target.write_bytes(gzip.compress(msg,mtime=0))
    else:
        assert total==json.loads(gzip.decompress(target.read_bytes()))['summary']


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--raw',type=Path)
    ap.add_argument('--binary',type=Path)
    ap.add_argument('--publish',action='store_true')
    ap.add_argument('--jobs',type=int,default=1)
    a=ap.parse_args()
    if not a.raw and (a.publish or a.binary):
        ap.error('--publish and --binary require --raw')
    run(a)
