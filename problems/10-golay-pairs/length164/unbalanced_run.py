"""Run the independent high-multiplicity searches at length 164."""

if not __debug__:
    raise RuntimeError('verification requires Python assertions, run without -O')

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import time

HERE = Path(__file__).resolve().parent
SHORT = [(4,3),(3,4),(4,2),(2,4),(3,3)]
LONG = [(3,2),(2,3),(4,1),(1,4)]

def tasks():
    for a,b in SHORT:
        for u in (1,2):
            yield a,b,u,0,(1<<10 if a+b==7 else 1<<14)
    for j in range(16):
        for a,b in LONG:
            for u in (1,2):
                yield a,b,u,j<<20,(j+1)<<20

def path(folder,task):
    a,b,u,lo,hi=task
    return folder / f'{a}{b}{u}-{lo:08d}.json'

def digest(file):
    return sha256(file.read_bytes()).hexdigest()

def run(args):
    binary=args.binary.resolve()
    source=HERE/'unbalanced.cpp'
    hashes={'source':digest(source),'binary':digest(binary)}
    folder=args.directory
    folder.mkdir(exist_ok=True,parents=True)
    assert 0 <= args.first < args.stop <= len(list(tasks()))
    for task in list(tasks())[args.first:args.stop]:
        key=path(folder,task)
        if key.is_file():
            r=json.loads(key.read_text())
            assert r['stats'][:5]==list(task) and r['hashes']==hashes
            continue
        start=time.monotonic()
        res=subprocess.run([str(binary),*map(str,task),str(args.threads)],
                           check=True,capture_output=True,text=True)
        assert hashes=={'source':digest(source),'binary':digest(binary)}
        stats=list(map(int,res.stderr.split()))
        assert len(stats)==9 and stats[:5]==list(task)
        rows=sorted(res.stdout.splitlines())
        assert len(set(rows))==len(rows)==stats[8]
        data=dict(hashes=hashes,stats=stats,rows=rows,
                  seconds=round(time.monotonic()-start,3),threads=args.threads)
        tmp=key.with_suffix('.tmp')
        tmp.write_text(json.dumps(data,sort_keys=True)+'\n')
        tmp.replace(key)
        print(time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),key.name,
              stats[5:],data['seconds'],flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('directory',type=Path)
    ap.add_argument('binary',type=Path)
    ap.add_argument('--threads',type=int,default=2)
    ap.add_argument('--first',type=int,default=0)
    ap.add_argument('--stop',type=int,default=len(list(tasks())))
    run(ap.parse_args())
