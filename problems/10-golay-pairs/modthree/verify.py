"""Reconstruct the 35 parameter cases, compare two traversals and check all lifts.

Use python3 -B verify.py from any directory. The optional --rerun DIR
compiles both programs in a fresh directory and repeats the full search.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from hashlib import sha256
from math import factorial
from pathlib import Path
from subprocess import run
import os
import terminal

HERE=Path(__file__).resolve().parent
RECORDS=HERE/'records'

def classical():
    # The parametrization is injective by the valuations at 5,13 and 2.
    return {2**a*10**b*26**c:a+4*b+9*c
            for a in range(10) for b in range(3) for c in range(2)
            if 2**a*10**b*26**c<=512}

def cases():
    out=defaultdict(list)
    family=classical()
    for s in range(1,10):
        for n in range(2,2**s+1,2):
            if n%3!=2**s%3:continue
            if n in family:
                if s>=family[n]:continue
            else:
                if n<170 or any(n%d==0 for d in range(3,n+1,4)):continue
            out[s].append(n)
    assert sum(len(z) for z in out.values())==35
    return dict(out)

def records(lines,is_second):
    tables={}
    pending=set()
    for line in lines:
        kind,*args=line.split()
        values=tuple(map(int,args))
        if kind=='hit':
            assert values not in pending
            pending.add(values)
            continue
        assert kind=='end'
        n,s,*counts=values
        assert (s,n) not in tables and min(counts)>=0
        if is_second:
            subsets,choices,two,single,nonempty,labelled,orders,signs,hits,winning,total=counts
            assert choices>=two>=single and orders>=winning
            assert (len({v[:-1] for v in pending}),len(pending))==(winning,hits)
            assert hits<=signs<=orders*2**(s-2)
            assert total==sum(multiplicity(v[2:-1]) for v in pending)
        else:
            subsets,choices,single,affine,nonempty,labelled,orders,hits=counts
            assert single>=affine>=nonempty
        assert subsets<=choices and choices>=single>=nonempty and labelled>=orders>=nonempty
        assert labelled<=factorial(s-2)*nonempty and hits==len(pending)
        for row in pending:
            assert len(row)==s+1 and sum(row[:-1])==n-1
            assert min(row[:-1])>=1 and row[0]<row[1] and 0<=row[-1]<2**(s-2)
        shared=(subsets,choices,single,nonempty,labelled,orders,hits)
        tables[s,n]=(counts,shared,pending)
        pending=set()
    assert not pending
    return tables

def multiplicity(v):
    r=1
    for t in Counter(v).values():r*=factorial(t)
    return r

def group_text(data):
    lines=[]
    for (s,n),(counts,_,hits) in sorted(data.items()):
        for v in sorted(hits):
            lines.append('hit '+' '.join(map(str,v)))
        lines.append('end '+' '.join(map(str,[n,s,*counts])))
    return '\n'.join(lines)+'\n'

def totals(records):
    return [sum(row) for row in zip(*(c for c,_,_ in records.values()))]

def verify_groups(a,b):
    targets={(s,n) for s,ns in cases().items() for n in ns}
    assert set(a)==set(b)==targets
    for key in targets:
        assert a[key][1:]==b[key][1:],key
    assert totals(a)==[4844531,158995709,942887,144946,64100,39137491,10466755,12262]
    print('complete',len(a),'groups',totals(a),flush=True)
    print('second',totals(b),flush=True)

def all_lags(a):
    lines=[]
    for (s,n),(_,_,hits) in sorted(a.items()):
        if not hits:continue
        h=Counter()
        tiles=Counter()
        for v in sorted(hits):
            length,cuts,fail=terminal.terminal(v)
            assert length==n and sum(fail.values())==8 and (0,0) not in fail
            tiles[tuple(j for j,_,_ in cuts)]+=1
            for (j,w),count in fail.items():
                assert 1<=j<n and w and w%3==0
                h[j,w]+=count
        if n==272:
            sides=Counter()
            for cuts,count in tiles.items():
                sides[1 in cuts,s-1 in cuts]+=count
            assert sides=={(True,False):3072,(False,True):3072,(True,True):4608}
        print(s,n,'assignments',len(hits),'trials',sum(h.values()),'largest first failure',
              max(j for j,w in h),'without cut',tiles[()],flush=True)
        for (j,w),count in sorted(h.items()):
            lines.append(' '.join(map(str,(s,n,j,w,count))))
    return '\n'.join(lines)+'\n'

def compile_and_run(folder,name):
    binary=folder/name
    run([os.environ.get('CXX','c++'),'-O3','-Wall','-Wextra','-std=c++17',
         HERE/(name+'.cpp'),'-o',binary],check=True)
    out=folder/(name+'.txt')
    with out.open('xb') as result:
        for s,ns in cases().items():
            run([binary,str(s),*map(str,ns)],check=True,stdout=result)
    return records(out.read_text().splitlines(),name=='independent')

def main():
    if not __debug__:raise RuntimeError('enable assertions')
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('--rerun',type=Path)
    args=cli.parse_args()
    names=('paths','independent')
    saved=[]
    for name in names:
        f=RECORDS/(name+'.txt')
        raw=f.read_bytes()
        data=records(raw.decode('ascii').splitlines(),name=='independent')
        assert group_text(data).encode('ascii')==raw
        print(name,sha256(raw).hexdigest())
        saved.append(data)
    verify_groups(*saved)
    if args.rerun:
        folder=args.rerun.resolve()
        folder.mkdir(exist_ok=True,parents=True)
        if any(folder.iterdir()):raise ValueError('Use an empty directory')
        redone=[]
        for name,expected in zip(names,saved):
            result=compile_and_run(folder,name)
            assert result==expected,name
            redone.append(result)
        verify_groups(*redone)
    assert all_lags(saved[0])==(RECORDS/'lags.txt').read_text()
    print('all original lag tests confirmed')

if __name__=='__main__':main()
