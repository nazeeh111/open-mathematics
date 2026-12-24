"""Generate rounded-direction certificates for exact elliptic designs.

Files in the output directory are reused only after verification.
"""
import argparse
from itertools import combinations
import json
from pathlib import Path
import math
import numpy as np
from finite import ASPECT,normalized,raw,rounded,transfer


def generate(m):
    rows=rounded(normalized(raw(m)[:-1]),places=20)
    a=np.array(rows,dtype=float)
    a/=np.linalg.norm(a,axis=1)[:,None]
    sets=np.array(list(combinations(range(2*m-1),m)),dtype=int)
    s=np.concatenate([np.linalg.svd(a[sets[i:i+4096]],compute_uv=False)[:,-1]
                      for i in range(0,len(sets),4096)])
    i=int(s.argmin())
    den=10**13
    p=math.floor(s[i]*den)
    return dict(format='bw-direction-v1',rows=rows,aspect=str(ASPECT),
                witness=sets[i].tolist(),lo=p-1,hi=p+2,den=den)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    parser.add_argument('sizes',nargs='+',type=int,choices=range(2,12))
    args=parser.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    for m in args.sizes:
        path=args.output/f'grid-{m}.json'
        exists=path.exists()
        rec=json.loads(path.read_text()) if exists else generate(m)
        if len(rec['rows'])!=2*m-1:
            raise ValueError('dimension mismatch')
        check=transfer(rec)
        if not exists:
            with path.open('x') as f:
                json.dump(rec,f,indent=2)
                f.write('\n')
        print(path,*check,flush=True)
