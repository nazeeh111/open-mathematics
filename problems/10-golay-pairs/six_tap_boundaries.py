"""Rebuild the six-tap prefix equations and replay the recorded LRAT row cores at 29."""
import argparse
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from quaternary_lifts import scan
from tap_prefix_lrat import check as check_lrat
from tap_prefix_sat import cadical

P = 29
ROOT = 12
HERE = Path(__file__).resolve().parent


def shapes():
    for pairs in (1,2,3):
        for midpoint in (0,1):
            singles=6-2*pairs-midpoint
            if singles<0:
                continue
            for paired in combinations(range(1,pairs+singles),pairs-1):
                for sides in product('LR',repeat=singles):
                    it=iter(sides)
                    yield ''.join('P' if j==0 or j in paired else next(it)
                                  for j in range(pairs+singles))+'M'*midpoint


def phase_class(w,p=P,root=ROOT):
    def orbit(x):
        return min(x%p,(-x)%p,(root*x)%p,(-root*x)%p)
    return min(tuple(sorted(orbit(x*pow(v,-1,p)) for x in w)) for v in set(w))


def shifted(totals,left,right,p=P,root=ROOT):
    increments={(a*right-root*b*left)%p for a,b in product((-1,1),repeat=2)}
    return {(a+b)%p for a in totals for b in increments}


def raw_candidates(shape,allowed,p=P,root=ROOT):
    states=[([(1,root)],shifted({0},1,root,p,root))]
    for kind in shape[1:]:
        new=[]
        for groups,totals in states:
            for t in totals:
                if kind=='L':
                    choices=[(t*pow(root,-1,p)%p,0)]
                elif kind=='R':
                    choices=[(0,-t%p)]
                elif kind=='M':
                    x=-t*pow(1-root,-1,p)%p
                    choices=[(x,x)]
                else:
                    choices=[(x,(root*x-t)%p) for x in range(1,p)]
                for x,y in choices:
                    if (x==0 and kind!='R') or (y==0 and kind!='L'):
                        continue
                    new.append((groups+[(x,y)],shifted(totals,x,y,p,root)))
        states=new
    for groups,totals in states:
        data=list(zip(shape,groups))
        w=tuple(x for k,(x,y) in data if k!='R')+tuple(y for k,(x,y) in reversed(data) if k in 'PR')
        if phase_class(w,p,root) not in allowed:
            continue
        for k,(x,y) in reversed(data):
            if k=='M':
                continue
            if (root*y-x)%p not in totals:
                break
            totals=shifted(totals,y,x,p,root)
        else:
            yield w


def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


@lru_cache(None)
def structure(shape):
    q=len(shape)
    midpoint=shape.endswith('M')
    width=q-int(midpoint)
    degree=(2,)*(q-1)+(() if midpoint else (1,))
    small=[(1,)*j+(0,)*(width-j) for j in range(q)]
    data=list(zip(shape,small))
    support=[v for k,v in data if k!='R']+[sub(degree,v) for k,v in reversed(data) if k in 'PR']
    return degree,support


def normalized_candidates(shape,allowed):
    degree,support=structure(shape)
    def parity(v,h):
        return sum(a*b for a,b in zip(v,h))%2
    chars=[[(-1)**parity(v,h) for v in support]
           for h in product((0,1),repeat=len(degree)) if parity(degree,h)==0]
    return sorted({min(tuple(x*c%P for x,c in zip(w,ch)) for ch in chars)
                   for w in raw_candidates(shape,allowed)})


def formula(shape,w,sites,chart=None):
    degree,support=structure(shape) if chart is None else chart
    zero=(0,)*len(degree)
    labels={}
    rows=[]
    for site in sites:
        if len(site)!=len(degree):
            raise ValueError('wrong gap dimension')
        terms=[]
        constant=0
        for j,e in enumerate(support):
            for ab,offset in enumerate((sub(degree,e),e)):
                at=sub(site,offset)
                if min(at)<0<max(at):
                    raise ValueError('site crosses a spacing boundary')
                if min(at)<0:
                    continue
                coeff=w[j]*(-ROOT if ab else 1)
                if at==zero:
                    constant+=coeff
                else:
                    ident=labels.setdefault((at,ab),1+len(labels))
                    terms.append((ident,coeff))
        rows.append((terms,constant))
    last=len(labels)
    clauses=[]
    owners=[]
    for i,(terms,constant) in enumerate(rows):
        start=len(clauses)
        if not terms:
            if constant%P:
                clauses.append([])
        else:
            split=len(terms)//2
            bits=list(range(last+1,last+1+P.bit_length()))
            last=bits[-1]
            for half,init,sign in [(terms[:split],constant,1),(terms[split:],0,-1)]:
                for vals in product((-1,1),repeat=len(half)):
                    value=sign*(init+sum(a*c for a,(_,c) in zip(vals,half)))%P
                    prefix=[-a*v for a,(v,c) in zip(vals,half)]
                    clauses.extend(prefix+[b if value>>k&1 else -b] for k,b in enumerate(bits))
        owners.extend([i]*(len(clauses)-start))
    return last,clauses,owners


def core(shape,w,sites,solver,chart=None):
    n,clauses,owners=formula(shape,w,sites,chart)
    with TemporaryDirectory() as tmp:
        cnf=Path(tmp)/'prefix.cnf'
        lrat=Path(tmp)/'proof.lrat'
        with cnf.open('w') as out:
            print(f'p cnf {n} {len(clauses)}',file=out)
            for row in clauses:print(*row,0,file=out)
        for extra in ([],['--plain']):
            result=subprocess.run([str(solver),'-q','--lrat','--no-binary',*extra,str(cnf),str(lrat)],
                                  capture_output=True)
            if result.returncode!=20:
                raise ValueError(f'no contradiction for {shape} {w}')
            try:
                indices=check_lrat(clauses,owners,lrat)
                return [sites[i] for i in sorted(set(indices))]
            except ValueError:
                if extra:raise
    raise RuntimeError('proof verification failed')


def replay(path):
    records=json.loads(path.read_text())
    if not __debug__:raise ValueError('run with Python assertions enabled')
    solver=cadical()
    allowed={tuple(w) for w in scan(P,6)['surviving_coefficients']}
    expected={(s,w) for s in shapes() for w in normalized_candidates(s,allowed)}
    proved=set()
    for s,word,geometry in records:
        w=tuple(word)
        if (s,w) not in expected or (s,w) in proved:
            raise ValueError('unexpected or repeated coefficient class')
        core(s,w,[tuple(q) for q in geometry],solver)
        proved.add((s,w))
    rest=expected-proved
    assert all(s.count('P')==1 and 'M' not in s for s,w in rest)
    print('normalized classes',len(expected),'excluded',len(proved),'remaining',len(rest))
    return rest


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('archive',type=Path)
    replay(cli.parse_args().archive)
