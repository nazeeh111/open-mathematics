"""Complete column catalogue for a skew first word fixed by 10.

The signed values in columns.json are witnesses, not inputs to the search
over first words. No bound on the absolute values in the second word is
used until the ideal upper bound is attained by distinct integer witnesses.
"""
from collections import Counter
from itertools import product
from math import gcd, prod, isqrt
from pathlib import Path
import json
from cosines import table
from periods import Z, order, root, char37, matrix, det, elementary, trial, valuation

here = Path(__file__).resolve().parent
ix = {u:k%12 for k,u in enumerate(Z)}


def expand(x):
    return [x[0]]+[x[1+ix[j]] for j in range(1,37)]


def corr(a):
    return [sum(x*a[i-s] for i,x in enumerate(a)) for s in range(len(a))]


def first():
    for a in product(range(-9,10,2),repeat=6):
        if sum(t*t for t in a)>102:
            continue
        b = a+tuple(-t for t in a)
        if all(b <= b[k:]+b[:k] for k in range(1,12)):
            yield (1,)+b


def sieve(x,cs):
    a = expand(x)
    for j in Z[:6]:
        z = 10**6+2*sum(t*cs[(111+9*j*k)%333] for k,t in enumerate(a))
        if abs(z)>44733500:
            return False
    return True


def assignments(t,basis,factors):
    even = []
    for p,a in factors:
        assert p!=37
        d = order(p,37)
        f = d//gcd(d,6)
        assert a%f == 0
        if d%2 == 0:
            if a%(2*f):
                return "parity",0,0
            even.append((p,a,f))
    for p,a,f in even:
        if any(e%2 for e in elementary(basis,p,a,f)):
            return "fixed",0,0
    fixed = other = 1
    ways = Counter({0:1})
    for p,a in factors:
        d = order(p,37)
        if d%2 == 0:
            continue
        f = d//gcd(d,6)
        vals = elementary(basis,p,a,f)
        if d!=1:
            assert d in (3,9)
            other *= prod(e+1 for e in vals)
            continue
        # Lift by p-powers. For a split prime all roots are in F_p.
        mod = p**a
        z = pow(root(p,37),p**(a-1),mod)
        assert pow(z,37,mod) == 1
        used = []
        for j in Z[:6]:
            v = sum(b*pow(z,i*j,mod) for i,b in enumerate(t))%mod
            e = a if not v else valuation(v,p)
            if not e:
                continue
            used.append(e)
            fixed *= e+1
            for h in (1,10,26):
                u = char37(p)*pow(j*h,31,37)
                nxt = Counter()
                for k,v in ways.items():
                    for i in range(e+1):
                        nxt[(k+i*u)%37] += v
                ways = nxt
        assert sorted(used) == vals
    assert ways[0] >= fixed and (ways[0]-fixed)%6 == 0
    return "kept",fixed*other,(ways[0]-fixed)*other


def check_y(x,rows,small,large):
    assert len(rows)==len(set(map(tuple,rows)))==small+large
    expect = [668*(j==0)-18-u for j,u in enumerate(corr(expand(x)))]
    size = Counter()
    for y in rows:
        assert all(type(u) is int and u%2 for u in y) and len(y) in (13,37)
        a = expand(y) if len(y)==13 else y
        assert sum(a)==1 and sum(i*v for i,v in enumerate(a))%37 == 0
        assert corr(a)==expect
        fixed = all(a[i]==a[i*10%37] for i in range(37))
        assert fixed==(len(y)==13)
        size[fixed] += 1
        if max(map(abs,y))>9:
            continue
        # Any affine invariance of a nonconstant residue word
        # has a unique center. The exceptional rows have none.
        shifts = [c for c in range(37)
                  if all((a[i]-a[(10*i+c)%37])%3==0 for i in range(37))]
        assert shifts==([0] if fixed else [])
        yield y
    assert (size[True],size[False])==(small,large)


def run():
    inputs = dict(json.loads((here/'factors.json').read_text()))
    assert all(trial(p) for p in {p for f in inputs.values() for p,a in f})
    book = {tuple(x):ys for x,ys in json.loads((here/'columns.json').read_text())}
    cs = table()
    assert isqrt(2001*10**12)+2*333 < 44733500
    stats = Counter()
    sizes = Counter()
    xs = []
    extra = set()
    for x in first():
        stats['all'] += 1
        if not sieve(x,cs):
            continue
        c = corr(expand(x))
        u = [668*(j==0)-55-y for j,y in enumerate(c)]
        assert all(v%4==0 for v in u)
        t = [v//4 for v in u]
        a = matrix(t)
        n = det(a)
        if n<=0:
            stats['negative'] += 1
            continue
        factors = inputs.pop(n)
        assert all(e>0 for p,e in factors) and len(set(p for p,e in factors))==len(factors)
        assert prod(p**e for p,e in factors)==n
        tag,small,large = assignments(t,a,factors)
        stats[tag] += 1
        if tag!='kept':
            continue
        rows = book.pop(x)
        ys = list(check_y(x,rows,small,large))
        sizes.update((len(y),max(map(abs,y))<=9) for y in rows)
        if ys:
            if any(len(y)==37 for y in ys):
                extra.add(len(xs))
            xs.append(list(x))
    assert not inputs and not book and xs==sorted(xs)
    print("columns",dict(stats),dict(sizes),"bounded first words",len(xs),
          "indices with exceptions",sorted(extra),flush=True)
    assert stats==dict(all=7920,negative=1,parity=256,fixed=8,kept=227)
    assert sizes=={(13,True):726,(13,False):90,(37,True):12}
    assert len(xs)==219 and extra=={145}
    return xs,extra


if __name__=="__main__":
    run()
