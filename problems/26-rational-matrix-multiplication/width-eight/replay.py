"""Replay the finite width-eight census and reconstruct its best scheme."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from flips import normalize
from verify import verify


def transpose(v):
    return [v[4*j+i] for i in range(4) for j in range(4)]


def decompose(m):
    for j in range(16):
        col=[r[j] for r in m]
        pivot=next((i for i,x in enumerate(col) if x),None)
        if pivot is None:
            continue
        line=[x/col[pivot] for x in m[pivot]]
        yield col,line
        m=[[x-a*b for x,b in zip(r,line)] for a,r in zip(col,m)]


def main(path,exe,output):
    data=[[[Fraction(x) for x in form] for form in term] for term in json.loads(path.read_text())]
    assert len(data)==48
    verify(path,48)
    for _,v,w in data:
        assert any(any(v[4*i+k] for i in range(4)) and
                   any(w[4*j+k] for j in range(4)) for k in range(4))
    rows=[normalize(row)[1] for _,v,w in data for row in (v,transpose(w))]
    result=subprocess.run([exe],input='\n'.join(' '.join(map(str,r)) for r in rows),
                          capture_output=True,text=True,check=True)
    print(result.stdout,end='')
    lines=result.stdout.splitlines()
    reported=int(lines[0].split()[3])
    args=lines[1].split()
    p,q,signs=map(int,(args[1],args[2],args[4]))
    wires=list(map(int,args[6:]))
    terms=[]
    for u,v,w in data:
        w=transpose(w)
        vv=[[0]*16 for _ in range(2)]
        ww=[[0]*16 for _ in range(2)]
        for channel,wire in enumerate(wires):
            copy,j=divmod(wire,4)
            layer,k=divmod(channel,4)
            sign=-1 if layer and signs>>k&1 else 1
            for i in range(4):
                if not layer or p>>i&1:
                    vv[copy][4*i+k]+=sign*v[4*i+j]
                if not layer or q>>i&1:
                    ww[copy][4*k+i]+=sign*w[4*j+i]
        # H multiplies A_ij by (1+P_j Q_i)^(-1) under trace pairing.
        uu=[x/(1+((p>>(i%4))&1)*((q>>(i//4))&1)) for i,x in enumerate(u)]
        m=[[sum(b[i]*c[j] for b,c in zip(vv,ww)) for j in range(16)] for i in range(16)]
        for b,c in decompose(m):
            terms.append([uu,b,transpose(c)])
    assert len(terms)==reported
    output.write_text(json.dumps(terms,default=str)+'\n')
    verify(output,reported)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('seed',type=Path)
    parser.add_argument('executable')
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    main(args.seed,args.executable,args.output)
