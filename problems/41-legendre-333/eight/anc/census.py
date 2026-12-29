"""Verify the arithmetic classification of pairs at distance eight.

Each of the 64 files and three prime lists can be checked separately.
Only a complete run checks prime membership and accounts for every orbit.
Use an empty or trusted private directory for --cache. The data themselves
are supplied in the anc directory of the source archive.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor,as_completed
from contextlib import contextmanager
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json,lzma,tarfile,zlib
import arithmetic as ar
import margins
import primes

if not __debug__:raise RuntimeError('Enable assertions.')
HERE=Path(__file__).resolve().parent
PRIME=[f'primes{j:02d}.txt.xz' for j in range(3)]
CASES=[f'cases{j:02d}.txt.xz' for j in range(64)]


def sha(data):return sha256(data).digest()


def check_bytes(p,info):
    size,checksum,length,content=info
    assert p.stat().st_size==size and sha(p.read_bytes()).hex()==checksum
    h=sha256()
    with lzma.open(p,'rb') as f:
        count=0
        while chunk:=f.read(1<<18):
            count+=len(chunk)
            h.update(chunk)
    assert count==length and h.hexdigest()==content


@contextmanager
def files(source,names):
    info=json.loads((HERE/'manifest.json').read_bytes())
    assert sorted(info)==CASES+PRIME
    if source is None:
        source=HERE if (HERE/CASES[0]).exists() else HERE.parent/'arxiv.tar.gz'
    assert names and set(names)<=info.keys()
    if source.is_dir():
        for name in names:check_bytes(source/name,info[name])
        yield source
        return
    # Only requested regular files with the precise published path
    # and size are streamed to a temporary directory.
    with TemporaryDirectory(prefix='census-') as d:
        base=Path(d)
        wanted={'anc/'+k:k for k in names}
        with tarfile.open(source,'r|gz') as tf:
            for m in tf:
                if m.name not in wanted:continue
                key=wanted[m.name]
                assert m.isfile() and m.size==info[key][0]
                with (base/key).open('xb') as f:f.write(tf.extractfile(m).read())
        for key in names:check_bytes(base/key,info[key])
        yield base


def version(p):
    return sha(Path(__file__).read_bytes())+sha(Path(ar.__file__).read_bytes())+sha(p.read_bytes())


def get(j,base,cache):
    p=base/CASES[j]
    tag=version(p)
    dst=cache/f'cases{j:02d}.z'
    data=dst.read_bytes()
    assert data[:32]==sha(tag+data[32:])
    metadata,ids=zlib.decompress(data[32:]).split(b'\n',1)
    assert len(ids)==8*min(32768,2096144-j*32768)
    marked,counts,gap,used,solutions=json.loads(metadata)
    return ids,marked,counts,gap,used,solutions


def one(j,base,cache):
    p=base/CASES[j]
    dst=cache/f'cases{j:02d}.z'
    tag=version(p)
    if not dst.exists():
        ids,m,c,g,ps,ys=ar.strip(p)
        assert len(ids)==8*min(32768,2096144-j*32768)
        raw=json.dumps([m,c,g,ps,ys],separators=(',',':')).encode()
        compressed=zlib.compress(raw+b'\n'+ids,2)
        new=dst.with_suffix('.tmp')
        new.write_bytes(sha(tag+compressed)+compressed)
        new.replace(dst)
    ids,m,c,g,ps,ys=get(j,base,cache)
    return len(ids)//8,m,len(ys)


def collate(base,cache,certified):
    keys=set()
    marked=0
    counts=Counter()
    gaps=[]
    solutions=[]
    for j in range(64):
        ids,m,c,g,ps,ys=get(j,base,cache)
        assert all(p in certified for p in ps)
        block={ids[i:i+8] for i in range(0,len(ids),8)}
        assert len(block)*8==len(ids) and not keys.intersection(block)
        keys.update(block)
        marked+=m
        counts.update(c)
        if g is not None:gaps.append(g)
        for word,y in ys:
            solutions.append(([ar.ALPHABET.index(i)for i in word],y))
    assert len(keys)==2096144 and marked==ar.size(8)==56406211
    assert counts==dict(even=181,unitary=1507057,fixed=18880,
                        character=522735,vectors=47291,choices=101142)
    assert min(gaps)==966
    assert solutions==[(p,m) for i,p,m,k,h in margins.prescribed_codes()]
    print('Classes',len(keys),'marked',marked,'solutions',len(solutions),
          'minimum positive gap',min(gaps))
    print('Class counts and choices',dict(counts))
    margins.verify()


def run(args,cache):
    ids=args.parts if args.parts is not None else list(range(64))
    assert len(set(ids))==len(ids) and all(0<=j<64 for j in ids)
    if args.primes:ids=[]
    names=[CASES[j]for j in ids]
    if args.parts is None:names+=PRIME
    with files(args.source,names)as base:
        print('Checked archive contents of',len(names),'files',flush=True)
        if args.data:return
        if ids:
            with ProcessPoolExecutor(max_workers=args.workers)as pool:
                done={pool.submit(one,j,base,cache):j for j in ids}
                for future in as_completed(done):
                    print('Part',done[future],future.result(),flush=True)
        if args.parts is not None:
            print('Parts only. Prime membership and global coverage are unchecked.')
            return
        ps=primes.verify([base/k for k in PRIME],args.workers,cache)
        assert len(ps)==3575195
        if args.primes:
            print('Prime tables only.')
            return
        good=set(ps)
        assert len(ps)==len(good)
        del ps
        collate(base,cache,good)


def main():
    p=ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group(required=True)
    g.add_argument('--parts',type=int,nargs='+',help='Check numbered parts only, 0 through 63.')
    g.add_argument('--data',action='store_true',help='Check archive integrity only.')
    g.add_argument('--primes',action='store_true',help='Check prime tables only.')
    g.add_argument('--full',action='store_true',help='Check all parts, primes and coverage.')
    p.add_argument('--cache',type=Path,help='Reuse only results computed locally with this code.')
    p.add_argument('--source',type=Path,help='Directory of xz files or the source tar.gz.')
    p.add_argument('--workers',type=int,default=1)
    args=p.parse_args()
    if args.workers<1:p.error('Use at least one worker.')
    if args.cache is not None:
        args.cache.mkdir(parents=True,exist_ok=True)
        run(args,args.cache)
    else:
        with TemporaryDirectory(prefix='census-check-')as d:run(args,Path(d))


if __name__=='__main__':main()
