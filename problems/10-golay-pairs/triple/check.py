"""Verify the integral-pair lists and all reciprocal-root tests."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from fractions import Fraction
from math import gcd
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os

HERE = Path(__file__).resolve().parent
RECORDS = HERE/'records'
NUM = {(5,5):1, (13,4):0, (13,5):1, (13,7):1, (13,10):4, (13,13):7,
       (17,5):1, (17,6):0, (17,8):2, (17,9):1, (17,11):13, (17,14):9}


def budgets():
    # Both nonconstant rows have a site at each end. Entries of
    # magnitude four leave at most one other site.
    for p in (5,13,17):
        for a,b in product(range(p//4+1),range(p//9+1)):
            ones = p-4*a-9*b
            n = ones + a + b
            if ones>=0 and n>=4:
                yield p,n,a,b


def canonical(rows):
    def transform(v,r,s):
        w = v[::-1] if r else v
        return tuple(a*(-1 if w[0]<0 else 1)*(-1 if s and i%2 else 1)
                     for i,a in enumerate(w))
    return min(tuple(sorted((transform(rows[0],j,s),transform(rows[1],k,s))))
               for j,k,s in product((0,1),repeat=3))


def normalize(s):
    while s and not s[-1]:
        s.pop()
    if s:
        s = [x/s[-1] for x in s]
    return s


def reciprocal(v):
    a = list(map(Fraction,v))
    b = a[::-1]
    while b:
        while len(a)>=len(b):
            c = a[-1]/b[-1]
            for i,x in enumerate(reversed(b),1):
                a[-i] -= c*x
            a = normalize(a)
        a,b = b,a
    # Phi_3, Phi_4, Phi_6 and Phi_8, besides the constant polynomial.
    g = tuple(normalize(a))
    assert g in ((1,), (1,1,1), (1,-1,1), (1,0,1), (1,0,0,0,1)), g
    return tuple(map(int,g))


def literal(rows,p,n,twos,threes):
    h = len(rows[0])-1
    a,b = rows
    assert len(b)==h+1 and a[0]*b[0]*a[h]*b[h]!=0
    counts = Counter(abs(x) for x in a+b if x)
    assert counts==Counter({1:n-twos-threes,2:twos,3:threes})
    assert gcd(*(i for v in rows for i,x in enumerate(v) if x))==1
    corr = [sum(x*y for v in rows for x,y in zip(v,v[k:])) for k in range(h+1)]
    assert corr==[p]+[0]*h
    for v in rows:
        reciprocal(v)
    return canonical(rows)


def family(line):
    # Exponents are vectors of their evaluations on the generators.
    # Test the displayed formulas simultaneously at every point of
    # the cone, including arbitrarily long integral spacings.
    before, after = line.split(' rays ')
    kind,n,*block = before.split()
    assert int(n)==11
    negative = int(block.pop(0)) if kind=='family' else 0
    gen = [(0,)+tuple(map(int,s.split())) for s in after[2:].split(' / ')]
    assert len(gen)==2 and all(len(t)==4 for t in gen)
    assert all(t==tuple(sorted(t)) for t in gen)
    age = list(zip(*gen))
    center = age[-1]
    zero = (0,0)
    def twice(v):
        return tuple(2*t for t in v)
    def mirror(v):
        return tuple(2*x-y for x,y in zip(center,v))
    rows = [{},{}]
    for i,item in enumerate(block):
        arm,k,w=map(int,item.split(':'))
        pos=mirror(age[k]) if arm%2 else age[k]
        v=rows[arm//2]
        assert pos not in v
        v[pos]=-w if negative>>i&1 else w
    assert len(block)==11
    a,b=sorted(rows,key=len,reverse=True)
    assert len(a)==6 and len(b)==5
    a={k:v*a[zero] for k,v in a.items()}
    b={k:v*b[zero] for k,v in b.items()}
    base=min(x for x in a if abs(a[x])==2)
    assert all(0<=x<=y for x,y in zip(base,center))
    assert 0<sum(base)<sum(center)
    span=twice(center)
    j=twice(base)
    assert any(a=={zero:1,base:2*s,j:1,mirror(j):1,mirror(base):-2*s,span:1}
               for s in (-1,1))
    assert any(b=={zero:1,j:-1,center:c,mirror(j):1,span:-1} for c in (-1,1))
    endpoints=tuple(sorted(Fraction(b,a) if a else float('inf')
                           for a,b in zip(base,center)))
    return endpoints


def parse(path,p,n,twos,threes,method):
    body=path.read_text().splitlines()
    keys,cones = set(),set()
    raw=families=0
    for line in body[:-1]:
        if line.startswith(('pair ','exact ')):
            _,m,s,t=line.split()
            assert int(m)==n
            rows=[tuple(ord(x)-69 for x in word) for word in (s,t)]
            keys.add(literal(rows,p,n,twos,threes))
            raw += 1
        elif line.startswith(('family ','cone ')):
            assert (p,n)==(17,11)
            cones.add(family(line))
            families += 1
        else:
            assert line.startswith('level ')
    tail=body[-1].split()
    assert tail[:2]==[('end' if method=='first' else 'done'),str(n)]
    assert raw==int(tail[tail.index('records')+1])
    assert families==int(tail[tail.index('families' if method=='first' else 'cones')+1])
    if (p,n)==(17,11):
        assert cones=={(1,Fraction(3,2)),(Fraction(3,2),2),(2,float('inf'))}
    if (p,n) in NUM:
        assert len(keys)==NUM[p,n]
    return keys,cones


def ternary():
    # The cited ternary classification is the input for the full
    # seventeen-site case. Re-enumerate signs on its supports here.
    classes=set()
    signs=0
    with (HERE.parent/'ternary'/'pairs.tsv').open() as f:
        next(f)
        for line in f:
            w,h,a,b,expected=line.split()
            if int(w)!=17:
                continue
            def convert(row):
                return tuple({'0':0,'+':1,'-':-1}[s] for s in row)
            rows = [convert(a),convert(b)]
            assert len(a)==int(h)
            rep=literal(rows,17,17,0,0)
            assert rep not in classes
            classes.add(rep)
            sites = [(i,j) for i,v in enumerate(rows) for j,x in enumerate(v) if x]
            groups = {}
            for i,(r,u) in enumerate(sites):
                for j,(s,v) in enumerate(sites[:i]):
                    if r==s:
                        groups.setdefault(u-v,[]).append((1<<i)|(1<<j))
            free = sum(1<<i for i,(_,j) in enumerate(sites) if j)
            m=free
            hits=0
            while True:
                if all(2*sum((e&m).bit_count()%2 for e in group)==len(group)
                       for group in groups.values()):
                    cur=[[0]*len(a) for _ in rows]
                    for i,(r,j) in enumerate(sites):
                        cur[r][j]=1-2*((m>>i)&1)
                    assert literal(cur,17,17,0,0)==rep
                    hits+=1
                if not m:
                    break
                m=(m-1)&free
            assert hits==int(expected)
            signs+=hits
    assert len(classes)==12
    print('Ternary seventeen-site supports',len(classes),'normalized signings',signs)
    return classes


def main():
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled')
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--rerun',choices=('small','weighted','all'))
    args=ap.parse_args()
    reference=ternary()
    assert {(p,n) for p,n,_,_ in budgets()}==set(NUM)|{(17,17)}
    with TemporaryDirectory() as tmp:
        d=Path(tmp)
        if args.rerun:
            for s in ('first','second'):
                run([os.environ.get('CXX','c++'),'-std=c++17','-O3','-Wall','-Wextra',
                     str(HERE/(s+'.cpp')),'-o',str(d/s)],check=True)
        for p,n,a,b in budgets():
            tested=[]
            for method in ('first','second'):
                name=f'{p}-{n}.{method}'
                redo=args.rerun=='all' or (args.rerun=='weighted' and n<17) or (
                    args.rerun=='small' and n<=11)
                if redo:
                    with (d/name).open('wb') as out:
                        run([str(d/method),str(n),str(a),str(b)],stdout=out,check=True)
                if n==17:
                    if redo:
                        assert parse(d/name,p,n,a,b,method)==(reference,set())
                    continue
                saved=RECORDS/name
                if redo:
                    assert (d/name).read_bytes()==saved.read_bytes()
                tested.append(parse(saved,p,n,a,b,method))
            if n!=17:
                assert tested[0]==tested[1]
                c,k=tested[0]
                print(p,n,'signed patterns',len(c),'one-parameter ranges',len(k))
    print('All records and reciprocal factors passed.')


if __name__=='__main__':
    main()
