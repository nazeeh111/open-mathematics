"""Round numerical directions and propose a bracket. Emit only if certified."""
import argparse
import json
import math
from pathlib import Path
import numpy as np
from search import unit, rowsets, values, write
from certify import verify


def certificate(a,digits=9,scale=10**11):
    if not (1<=digits<=14 and 1<=scale<=10**15):
        raise ValueError('precision outside supported range')
    x=np.rint(scale*unit(a)).astype(np.int64)
    b=unit(x)
    sets=rowsets(b)
    sv=values(b,sets)
    k=int(sv.argmin())
    den=10**digits
    lo=math.floor(float(sv[k])*den)
    if lo<=0:
        raise ValueError('insufficient bracket precision or singular design')
    out=dict(format='bw-direction-v1',rows=x.tolist(),lo=lo,hi=lo+1,den=den,
             witness=sets[k].tolist())
    verify(out)
    return out


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--digits',type=int,default=9)
    p.add_argument('--scale',type=int,default=10**11)
    a=p.parse_args()
    data=json.loads(a.input.read_text())
    if data.get('format')=='bw-cyclic-v1':
        from check_cyclic import verify as check
        from cyclic import realize
        check(data)
        matrix=realize(data)
    else:
        matrix=data['matrix']
        if 'history' in data and abs(float(values(unit(matrix),rowsets(unit(matrix))).min())-
                                     data['history'][-1])>1.e-10:
            raise ValueError('checkpoint failed replay')
    rec=certificate(matrix,a.digits,a.scale)
    if a.output.exists() and json.loads(a.output.read_text())!=rec:
        raise ValueError('existing certificate differs, choose a new path')
    write(a.output,rec)
    print(a.output,rec['lo'],rec['hi'],rec['den'])
