"""Run disjoint vector search shards, recording all exact outputs and checksums."""

if not __debug__:
    raise RuntimeError('verification requires Python assertions, run without -O')

import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import time

HERE=Path(__file__).resolve().parent

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def collect(out,log,sw,a,fix,lo,hi):
    raw=log.splitlines()
    stats=list(map(int,raw[0].split()))
    assert stats[:5]==[sw,a,fix,lo,hi] and len(stats)==8+fix
    assert sum(stats[7:])==hi-lo and stats[6]<=stats[5]<=(hi-lo)<<(40-fix)
    triples=sorted((int(i),int(h,16),int(k,16)) for i,h,k in
                   (line.split() for line in out.splitlines()))
    assert len(set(triples))==len(triples)
    for i,h,k in triples:
        assert lo<=i%2**fix<hi and i<1<<40
        assert (h>>1)&((1<<40)-1)==i
    body=''.join(f'{i} {h:x} {k:x}\n' for i,h,k in triples).encode()
    return dict(stats=stats,records=len(triples),sha256=sha256(body).hexdigest()),body

def save(path,data):
    assert not path.exists()
    temp=path.with_suffix(path.suffix+'.tmp')
    temp.write_bytes(data)
    temp.replace(path)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('directory',type=Path)
    ap.add_argument('binary',type=Path)
    ap.add_argument('a',type=int,choices=[3,4])
    ap.add_argument('--fix',type=int,default=34)
    ap.add_argument('--threads',type=int,default=8)
    ap.add_argument('--first',type=int,default=0)
    ap.add_argument('--stop',type=int,default=512)
    ap.add_argument('--swaps',type=int,choices=(0,1),nargs='+',default=[0,1])
    ap.add_argument('--width',type=int,default=25)
    ap.add_argument('--descending',action='store_true',help='Assist a forward run, ending before the ranges meet')
    args=ap.parse_args()
    folder=args.directory
    folder.mkdir(exist_ok=True,parents=True)
    binary=args.binary.resolve()
    kernel='quarter.cpp' if args.a==4 else 'vector.cpp'
    hashes={s.name:digest(s) for s in [HERE/kernel,HERE/'split.cpp',binary]}
    assert 0<=args.first<args.stop<=1<<(args.fix-args.width)
    spins=range(args.first,args.stop)
    for ix in (reversed(spins) if args.descending else spins):
        if args.descending and ix>=4 and (folder/f'0-{args.a}-{ix-4:05d}.json').is_file():
            break
        for sw in args.swaps:
            a=args.a
            tag=f'{sw}-{a}-{ix:05d}'
            lo=ix<<args.width
            hi=(ix+1)<<args.width
            command=[str(binary),str(sw),str(a),str(lo),str(hi),str(args.threads)]
            record=folder/(tag+'.json')
            archive=folder/(tag+'.txt.gz')
            if record.exists():
                r=json.loads(record.read_bytes())
                assert r['stats'][:5]==[sw,a,args.fix,lo,hi]
                assert sha256(gzip.decompress(archive.read_bytes())).hexdigest()==r['sha256']
                continue
            assert digest(binary)==hashes[binary.name]
            start=time.monotonic()
            res=subprocess.run(command,capture_output=True,text=True,check=True)
            elapsed=round(time.monotonic()-start,3)
            meta,body=collect(res.stdout,res.stderr,sw,a,args.fix,lo,hi)
            assert digest(binary)==hashes[binary.name]
            meta.update(hashes=hashes,threads=args.threads,seconds=elapsed)
            if archive.exists():
                assert gzip.decompress(archive.read_bytes())==body
            else:
                save(archive,gzip.compress(body,mtime=0))
            save(record,(json.dumps(meta,sort_keys=True)+'\n').encode())
            print(time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),tag,meta['stats'][5:7],meta['records'],elapsed,flush=True)

if __name__=='__main__':
    main()
