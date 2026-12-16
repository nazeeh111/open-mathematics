"""Visit the balanced length-164 searches by increasing T[1..40] prefixes.

For each of (3,0), (3,1), (4,0), (4,1) in the (a,swap) notation use
0 <= job < 256. Each interval accounts for exactly 2^32 labels.
"""

if not __debug__:
    raise RuntimeError('verification requires Python assertions, run without -O')

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import time

HERE=Path(__file__).resolve().parent
WIDTH=25

def sha(p):
    return sha256(p.read_bytes()).hexdigest()

def filename(root,a,sw,job):
    return root/f'{a}-{sw}-{job:03d}.json'

def parse(stats,a,sw,job,rows):
    lo=job<<WIDTH
    assert stats[:6]==[a,sw,33,lo,lo+(1<<WIDTH),1<<32]
    assert len(stats)==44 and sum(stats[10:])==1<<WIDTH and min(stats)>=0
    assert stats[6]<=stats[5] and stats[7]<=stats[6]
    regular=((1<<164)-1)//5
    # J/(1+z^2) in the binary polynomial ring has word 1100 repeated.
    assert stats[8]==int(a==4 and (((regular>>1)%(1<<33))>>WIDTH)==job)
    # The triangular prefix matrix has diagonal 1+T_i. All its entries
    # vanish for the all-ones prefix, where k=P modulo z^34.
    assert stats[10]==int(job==0) and stats[43]==int(job==255)
    assert stats[7]+stats[8]<=stats[6]
    assert len(rows)==stats[9] and rows==sorted(set(rows))
    assert len({row.split()[0] for row in rows})+stats[8]<=stats[6]
    for row in rows:
        label,k,h=row.split()
        label=int(label);k=int(k,16);h=int(h,16)
        assert row==f'{label} {k:x} {h:x}'
        assert 0<=label<1<<40 and (label%(1<<33))>>WIDTH==job
        assert k&h&1 and k<1<<83 and h<1<<82

def run(options):
    a,sw=options.a,options.swap
    first,stop=options.first,options.stop
    assert 0<=first<stop<=256 and options.threads>=1
    root=options.directory
    root.mkdir(exist_ok=True,parents=True)
    exe=options.binary.resolve()
    def hashes():
        return [sha(HERE/'transpose.cpp'),sha(exe)]
    pins=hashes()
    for job in range(first,stop):
        path=filename(root,a,sw,job)
        if path.exists():
            data=json.loads(path.read_bytes())
            assert data['pins']==pins
            parse(data['stats'],a,sw,job,data['rows'])
            continue
        start=time.monotonic()
        args=[a,sw,job<<WIDTH,(job+1)<<WIDTH,options.threads]
        p=subprocess.run([str(exe),*map(str,args)],text=True,capture_output=True)
        if p.returncode:
            raise ArithmeticError((args,p.returncode,p.stderr[-500:]))
        stats=list(map(int,p.stderr.split()))
        rows=sorted(p.stdout.splitlines())
        assert hashes()==pins
        parse(stats,a,sw,job,rows)
        elapsed=round(time.monotonic()-start,3)
        data=dict(stats=stats,rows=rows,pins=pins,seconds=elapsed,threads=options.threads)
        tmp=path.with_suffix('.tmp')
        assert not path.exists()
        tmp.write_text(json.dumps(data,sort_keys=True)+'\n')
        tmp.replace(path)
        print(time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),path.name,
              stats[6:10],elapsed,flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('directory',type=Path)
    ap.add_argument('binary',type=Path)
    ap.add_argument('a',type=int,choices=[3,4])
    ap.add_argument('swap',type=int,choices=[0,1])
    ap.add_argument('--first',type=int,default=0)
    ap.add_argument('--stop',type=int,default=256)
    ap.add_argument('--threads',type=int,default=4)
    run(ap.parse_args())
