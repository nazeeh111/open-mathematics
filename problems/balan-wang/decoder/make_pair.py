"""Propose pairs testing the sharp noise guarantee near a worst row set.

Floating point proposes one vector. The proof replay in compare.py uses only rationals.
"""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import numpy as np
from recover import decode,store,require,dot,identical
from verify import verify


def determinant(rows):
    h=[list(r) for r in rows]
    n=len(h)
    sign=last=1
    for j in range(n-1):
        i=next((k for k in range(j,n) if h[k][j]),None)
        if i is None:
            return 0
        if i!=j:
            h[i],h[j]=h[j],h[i]
            sign=-sign
        p=h[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                val,rem=divmod(h[i][k]*p-h[i][j]*h[j][k],last)
                require(not rem,'determinant')
                h[i][k]=val
        last=p
    return sign*h[-1][-1]


def propose(rec):
    require(rec['format']=='bw-direction-v1','need integer directions')
    rows=rec['rows']
    n=len(rows); m=len(rows[0])
    b=rec['witness']
    c=[r for j,r in enumerate(rows) if j not in b]
    normal=[(-1)**i*determinant([r[:i]+r[i+1:] for r in c]) for i in range(m)]
    require(any(normal) and all(not dot(r,normal) for r in c),'kernel')
    a=np.asarray(rows,dtype=float)
    a/=np.linalg.norm(a,axis=1,keepdims=True)
    x=np.linalg.svd(a[b])[2][-1]
    u=[F(round(t*10**8),10**8) for t in x.tolist()]
    v=[F(8*z,max(map(abs,normal))) for z in normal]
    require(all(dot(rows[j],v) for j in b),'kernel support')
    while any(abs(dot(rows[j],v))<=abs(dot(rows[j],u)) for j in b):
        v=[2*z for z in v]
    data=[abs(dot(r,v if j in b else u)) for j,r in enumerate(rows)]
    return dict(format='bw-observation-v1',rows=rows,data=list(map(str,data)),
                lower_squared=str(F(rec['lo'],rec['den'])**2),
                pair=dict(u=list(map(str,u)),v=list(map(str,v)),basis=b))


def run(file,dest):
    rec=json.loads(Path(file).read_text())
    m=len(rec['rows'][0])
    path=dest/f'pair-{m}.json'
    if path.exists():
        old=json.loads(path.read_text())
        obs=old['observation']
        require(identical(obs['rows'],rec['rows']) and identical(obs['pair']['basis'],rec['witness'])
                and obs['lower_squared']==str(F(rec['lo'],rec['den'])**2),'wrong input')
        require(identical(decode(obs),old),'changed output')
        print(verify(old),flush=True)
    else:
        output=decode(propose(rec))
        print(verify(output),flush=True)
        store(path,output)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('frames',nargs='+',type=Path)
    parser.add_argument('--dir',type=Path,required=True)
    args=parser.parse_args()
    for path in args.frames:
        run(path,args.dir)
