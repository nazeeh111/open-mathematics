"""Remove one dimension by projection, then delete one measurement and renormalize."""
import argparse
import itertools
import json
from pathlib import Path
import numpy as np
from search import rowsets, unit, values, write, smooth, polish, start
from cyclic import realize
from check_cyclic import verify as check_cycle
from certify import verify as check_integer


def load_record(path):
    r=json.loads(Path(path).read_text())
    if r.get('format')=='bw-direction-v1':
        check_integer(r)
        return unit(r['rows'])
    if r.get('format')=='bw-cyclic-v1':
        check_cycle(r)
        return realize(r)
    a=unit(r['matrix'])
    if abs(values(a,rowsets(a)).min()-r['history'][-1])>1e-10:
        raise ValueError('checkpoint score mismatch')
    return a


def contract(a,i,j):
    n,m=a.shape
    if i==j or not (0<=i<n and 0<=j<n and m>2):
        raise ValueError('need two different row indices and m >= 3')
    q,_=np.linalg.qr(a[i,:,None],mode='complete')
    return unit(np.delete(a,[i,j],axis=0)@q[:,1:])


def reduce_once(a,transitive=False):
    """For a fixed contracted row all possible discarded rows share the same SVDs."""
    n,m=a.shape
    high=-1.
    sets=np.array(list(itertools.combinations(range(n-1),m-1)),dtype=np.int32)
    for i in range(1 if transitive else n):
        q,_=np.linalg.qr(a[i,:,None],mode='complete')
        kept=np.delete(np.arange(n),i)
        b=unit(a[kept]@q[:,1:])
        scores=values(b,sets)
        for d,j in enumerate(kept):
            score=float(np.min(scores[np.all(sets!=d,axis=1)]))
            if score>high+1e-13:
                high=score
                pair=i,int(j)
    return pair,contract(a,*pair)


def descend(path,directory,limit,refine):
    a=load_record(path)
    parent=json.loads(Path(path).read_text())
    top=a.shape[1]
    if not 2<=limit<top:
        raise ValueError('require 2 <= limit < initial rank')
    transitive=parent.get('format')=='bw-cyclic-v1'
    for m in range(top-1,limit-1,-1):
        previous=a
        out=directory/f'from{top}-m{m}.json'
        if out.exists():
            old=json.loads(out.read_text())
            if old['config']!=dict(m=m,refine=refine) or old['parent']!=parent:
                raise ValueError('checkpoint configuration or parent changed')
            a=load_record(out)
            original=contract(previous,*old['pair'])
            if abs(values(original,rowsets(original)).min()-old['history'][0])>1.e-10:
                raise ValueError('projection score mismatch')
        else:
            pair,a=reduce_once(previous,transitive)
            sets=rowsets(a)
            hist=[float(values(a,sets).min())]
            if refine and m<=refine:
                a=smooth(a,sets,0.01*hist[-1],60)
                hist.append(float(values(a,sets).min()))
                a=polish(a,sets,100)
                hist.append(float(values(a,sets).min()))
            write(out,dict(config=dict(m=m,refine=refine),pair=pair,history=hist,
                           parent=parent,matrix=a.tolist()))
        parent=json.loads(out.read_text())
        print(m,parent['pair'],parent['history'],flush=True)
        transitive=False


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path)
    p.add_argument('--dir',type=Path,default=Path('descents'))
    p.add_argument('--limit',type=int,default=3)
    p.add_argument('--refine',type=int,default=0,help='refine each output with rank at most this value')
    arg=p.parse_args()
    descend(arg.source,arg.dir,arg.limit,arg.refine)
