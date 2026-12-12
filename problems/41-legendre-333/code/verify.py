"""Check the archived records, independent certificates, and ALL sign examples.

No C++ compiler is required here. Recomputing the exhaustive jobs from
scratch is a separate action performed by replay.py.
"""
from contextlib import redirect_stdout
from io import StringIO
import json
from math import gcd
from pathlib import Path
import re
import runpy

import check_pair
import check_partial
from lift import check as check_projection, project, demand
import graphs
import residuals
import separation
import six
import symmetric_check
import verify_joins
import walk_search

CODE=Path(__file__).resolve().parent
D=CODE.parent
E=D/'evidence'
EXPECTED={
    'trivial':(1,1,172), 'distinct':(121,211,166),
    'id1-axes':(73,73,160), 'id3-axes':(10,10,186),
    'id4':(121,121,144), 'id5':(211,211,150),
    'id1':(73,73,306), 'id3':(10,10,300)
}


def record(name):
    return json.loads((E/name).read_text())


def check_output(tool,filename):
    buffer=StringIO()
    with redirect_stdout(buffer):
        runpy.run_path(str(CODE/tool),run_name='__main__')
    demand(buffer.getvalue()==(E/filename).read_text(),tool+" output")


def group(x):
    # Independent of the centering formula. Every cyclic permutation of x
    # occurs as a contiguous subword of x+x.
    s=bytes(t+1 for t in x+x)
    return {h for h in range(1,333) if gcd(h,333)==1 and
            bytes(1+x[(i*h)%333] for i in range(333)) in s}


def witnesses():
    check_pair.selftest()
    lags=record('lags.json')
    demand(set(lags)==set(EXPECTED))
    for name,(u,v,errors) in EXPECTED.items():
        pair=record('witnesses/'+name+'.json')
        full=check_pair.check(pair)
        demand(full['sums']==[1,1] and not full['accepted'])
        demand(len(full['failed_lags'])==errors and full['correlations']==lags[name],
               "direct lag check "+name)
        for d in (3,9,37,111):
            check_projection(*(project(x,d) for x in pair))
        for x,g in zip(pair,(u,v)):
            demand(group(x)=={1,g,g*g%333}, "affine group "+name)
        if name not in ('id1','id3'):
            sign=check_partial.check(pair)
            demand(sign['bad_unit_lags']==errors and sign['correlations']==lags[name])
            demand(graphs.defects(*pair)==[s for s in full['failed_lags'] if s<=166])
        if name=='trivial':
            text=(D/'paper'/'limits.tex').read_text()
            raw=re.findall(r"^[-+]{37}$",text,re.MULTILINE)
            want=[''.join('+' if c==1 else '-' for c in x) for x in pair]
            demand(len(raw)==18 and [''.join(raw[:9]),''.join(raw[9:])]==want)
            demand(lags[name][2]==14)
    print("eight marginal examples checked, six also pass all 116 nonunit lags")
    graphs.verify(record('graphs.json'))


def nine():
    # Compare the two methods line by line after putting them in the same units.
    records=(E/'nine.txt').read_text().split('power ')[1:]
    keys=dihedral=fix=orbits=0
    other=[]
    lower=[]
    for block in records:
        lines=block.splitlines()
        power=int(lines[0].split()[0])
        a,b=lines[1].split(),lines[2].split()
        k,o=int(a[1]),int(a[5])
        raw,d,f,n=map(int,b[1:8:2])
        demand(3*n==d+2*f)
        other.append(' '.join(map(str,(power,k,o,raw,d,n))))
        keys+=k
        dihedral+=d
        fix+=f
        orbits+=n
        lower.append(int(next(t for t in lines if t.startswith('minima ')).split()[2]))
    demand(other==(E/'independent-nine.txt').read_text().splitlines())
    demand((keys,dihedral,fix,orbits)==(153050,1208755,88,402977))
    demand(lower==[15,13,9,9,9,5,5,5])
    check_output('check_gap.py','check-gap.txt')
    print("length nine:",orbits,"classes, independent distance test passed")


def counts():
    lines=[s for s in (E/'catalog37.txt').read_text().splitlines() if s.startswith('split ')]
    demand(lines==(E/'independent37.txt').read_text().splitlines())
    demand([int(v.split()[1]) for v in lines]==list(range(13)))
    demand(sum(int(v.split()[-3]) for v in lines)==1777795)
    demand(sum(int(v.split()[-1]) for v in lines)==85285434)
    demand(json.loads(json.dumps(six.catalog()))==record('six.json'))
    print("length 37 under H3: totals agree for all 13 splits")
    print("length 111 under H6: nine classes recomputed")


def walks():
    lines=(E/'walk.txt').read_text().splitlines()
    best=record('walk-best.json')
    keys=set()
    groups=walk_search.START
    for line in lines:
        h,seed,steps,accepted,at,obj,energy,miss=map(int,line.split())
        key=h,seed,steps
        demand(key not in keys and 0<=accepted<=steps and 0<=at<=steps)
        demand(0<obj<=energy and 0<miss<=166)
        keys.add(key)
    demand(keys=={(h,*walk_search.config(j)) for h in groups for j in range(9)})
    for h in groups:
        rows=best[str(h)]
        z=check_pair.check(rows)
        demand(not z['accepted'] and z['sums']==[1,1])
        line=min((t for t in lines if int(t.split()[0])==h),
                 key=lambda s:tuple(map(int,s.split()[-2:])))
        signs=''.join(''.join('+' if c>0 else '-' for c in x)+'\n' for x in rows)
        walk_search.validate(line+'\n'+signs,h,*map(int,line.split()[1:3]))
    print("45 search records and five best outputs checked, no accepted pair")


def verify():
    if not __debug__:
        raise SystemExit("Run without -O or PYTHONOPTIMIZE.")
    check_output('audit.py','audit.txt')
    verify_joins.verify(E)
    symmetric_check.verify()
    separation.verify(E/'separation.json')
    nine()
    counts()
    witnesses()
    residuals.verify()
    walks()
    print("Recorded results and certificates verified. Full search coverage is NOT claimed.")


if __name__=='__main__':
    verify()
