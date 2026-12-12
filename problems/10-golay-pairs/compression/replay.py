"""Replay the equal-difference exclusion with both independent enumerators."""
if not __debug__:
    raise RuntimeError('verification requires Python assertions, run without -O')

import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
CHECKS=[5,9,13,17,21,25,29,33,37,41]
MAXIMUM=125

def half_lengths(limit):
    return [m for m in range(7,limit+1,2) if all(m%d for d in range(3,m+1,4))]

def read(path,independent):
    count={}
    positives=[]
    lines=path.read_text().splitlines()
    for line in lines:
        key,*values=line.split()
        if key=='hit':
            m=int(values[0])
            if independent:
                assert len(values)==2 and len(values[1])==m
                mask=int(values[1][::-1],2)
            else:
                assert len(values)==4
                mask=int(values[3],16)
            positives.append((m,mask))
            continue
        assert key==('checked' if independent else 'summary')
        if independent:
            m,reduced,cuts,leaves,hits=map(int,values)
        else:
            m,reduced,nodes,cuts,leaves,hits=map(int,values)
            assert nodes>=leaves+cuts
        assert (m,reduced) not in count and 0<=hits<=leaves and cuts>=0
        count[m,reduced]=(cuts,leaves,hits)
    assert Counter((m,0) for m,v in positives)==Counter({k:t[2] for k,t in count.items() if t[2]})
    return count,sorted(positives)

def compare(work,limit):
    targets=half_lengths(limit)
    combined={}
    inputs={}
    for tag,flag,ms in [('control',0,CHECKS),('sweep',1,targets)]:
        assert ms
        files=[work/(name+'-'+tag+'.txt') for name in ('windows','distances')]
        records,yes=read(files[0],False)
        assert (records,yes)==read(files[1],True)
        assert yes==([] if flag else [(5,5),(5,19)])
        assert set(records)=={(m,flag) for m in ms}
        assert all(flag or cuts==0 for cuts,_,_ in records.values())
        combined[tag]=[dict(m=m,cutoffs=records[m,flag][0],tested=records[m,flag][1],
                            survivors=records[m,flag][2]) for m in ms]
        for f in files:
            inputs[f.name]=sha256(f.read_bytes()).hexdigest()
    for name in ['sweep.cpp','check_sweep.cpp','check.py']:
        inputs[name]=sha256((ROOT/name).read_bytes()).hexdigest()
    raw=subprocess.check_output([sys.executable,str(ROOT/'check.py')])
    assert raw==(ROOT/'controls.txt').read_bytes()
    inputs['controls.txt']=sha256(raw).hexdigest()
    return dict(limit=limit,files=inputs,**combined)

def build(work,compiler,limit):
    work.mkdir(exist_ok=True,parents=True)
    for src,name in [('sweep','windows'),('check_sweep','distances')]:
        exe=work/name
        subprocess.run([compiler,'-O3','-std=c++17','-Wall','-Wextra','-Werror',
                        str(ROOT/(src+'.cpp')),'-o',str(exe)],check=True)
        for tag,flag,ms in [('control',0,CHECKS),('sweep',1,half_lengths(limit))]:
            with (work/(name+'-'+tag+'.txt')).open('w') as out:
                subprocess.run([str(exe),str(flag),*map(str,ms)],check=True,stdout=out)

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--rebuild',type=Path)
    cli.add_argument('--compiler',default='c++')
    cli.add_argument('--publish',action='store_true')
    args=cli.parse_args()
    here=ROOT/'certified'
    if args.rebuild:
        assert not args.publish
        work=args.rebuild.resolve()
        assert work!=here
        build(work,args.compiler,MAXIMUM)
    else:
        work=here
    receipt=compare(work,MAXIMUM)
    encoded=json.dumps(receipt,sort_keys=True,indent=2)+'\n'
    if args.publish:
        (here/'counts.json').write_text(encoded)
    else:
        assert encoded==(here/'counts.json').read_text()
    print('verified',len(receipt['sweep']),'odd half-lengths,',
          sum(row['tested'] for row in receipt['sweep']),'explicit masks,',
          sum(row['survivors'] for row in receipt['sweep']),'survivors')

if __name__=='__main__':main()
