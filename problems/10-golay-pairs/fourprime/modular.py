"""Count modular pairs from normalized mask tables, with no orientation quotient.

Use bit operations for nonwrapping edges. For each lag the next sign
condition is the second binary digit of the number of negative products
after solving its parity. The code also checks surviving original rows.
"""

import argparse
from collections import Counter
from pathlib import Path
from math import gcd
import json
import subprocess

if not __debug__:
    raise RuntimeError("run without -O")

from replay import product, star, lag, ROOT, HERE, ones
from short import read
from progressions import masks as exceptional

C=HERE/'certified'
D=ROOT/'length164'/'certified'


def smaller(p,exe):
    n=2*p
    if p in (5,13,29,37):
        name=C/f'small-{p}.txt'
        limits=(p,0,1<<(p//2))
        if exe is not None:
            buf=subprocess.check_output([str(exe.resolve()),*map(str,limits),'--emit','--orbits'])
            assert buf==name.read_bytes()
        _,triples=read(limits,name.read_bytes())
        return [(s,t) for _,s,t in triples]
    records=(D/'signs82.tsv' if p==41 else C/f'signs-{n}.tsv')
    return from_file(records)


def from_file(f):
    return [(int(words[1],16),int(words[2],16))
            for line in f.read_text().splitlines() for words in [line.split()]]


def larger(p):
    if p==5:
        from replay import check_traversals
        return check_traversals(p,C,None,False)[0]
    return from_file(D/'signs.tsv' if p==41 else C/f'signs-{4*p}.tsv')


def parity(n,s,t):
    # Simultaneously obtain a particular signing and a basis of differences.
    eq={}
    u,v=s&~t,s&t
    for d in range(1,n):
        edges=(u&(u>>d))|(v&(v>>d))
        count=edges.bit_count()
        assert count%2==0
        value=count//2%2
        row=edges^(edges<<d)
        while row:
            i=row.bit_length()-1
            if i not in eq:
                eq[i]=(row,value)
                break
            e,c=eq[i]
            row^=e
            value^=c
        else:
            if value:
                return None
    def solve(x,b):
        for i in sorted(eq):
            e,c=eq[i]
            if ((e&x).bit_count()+b*c)%2:
                x^=1<<i
        return x
    return solve(0,1),[solve(1<<i,0) for i in lag.ones(s) if i not in eq]


def lifts(n,s,t,x):
    # The negative bits of X,Y from the signed reduction have the
    # same value x on S. On its reversal, X has (x xor V) reversed.
    y=x|star(x^(s&t),n)
    z=y^s^ones(n)
    assert ones(n)^y^star(z,n)==t
    return y,z


def raw_lags(n,x,y):
    for d in range(1,n):
        m=ones(n-d)
        yield 2*(n-d-((x^(x>>d))&m).bit_count()-((y^(y>>d))&m).bit_count())


def profile(n,s,t,x):
    return tuple(raw_lags(n,*lifts(n,s,t,x)))


def check_parity(n,s,t,x):
    u,v=s&~t,s&t
    values=profile(n,s,t,x)
    for d,c in enumerate(values,1):
        starts=(u&(u>>d))|(v&(v>>d))
        expected=4*(starts.bit_count()-2*((x^(x>>d))&starts).bit_count())
        assert c==expected and c%16==0
    return values


def refine(n,s,t,x,basis):
    """Extract all linear consequences by eliminating quadratic terms.

    A second digit is quadratic in affine bits. Its values at zero,
    singletons and pairs specify it completely. Pivot on products first,
    substitute all linear consequences, and repeat. An inconsistent
    equation returns None. If no progress is made we enumerate the
    remaining points, subject to the explicit size guard below.
    """
    while True:
        def digit(z):
            y,w=lifts(n,s,t,z)
            return sum(((a//16)&1)<<i for i,a in enumerate(raw_lags(n,y,w)))
        c=digit(x)
        f=[digit(x^a)^c for a in basis]
        quadratics=[digit(x^a^b)^f[i]^f[j]^c for i,a in enumerate(basis)
                    for j,b in enumerate(basis[:i])]
        piv={}
        def reduce(y):
            while y:
                k=y.bit_length()
                if k not in piv:
                    break
                y^=piv[k]
            return y
        for v in quadratics:
            v=reduce(v)
            if v:
                piv[v.bit_length()]=v
        # Projection must remove every pivot including those below a
        # nonpivot bit. Stopping at the leading nonpivot is not linear.
        order=sorted(piv,reverse=True)
        def project(y):
            for k in order:
                if (y>>(k-1))&1:
                    y^=piv[k]
            return y
        assert all(project(v)==0 for v in quadratics)
        lin={}
        new=[]
        for h,old in zip(f,basis):
            v=project(h)
            while v:
                k=v.bit_length()
                if k not in lin:
                    lin[k]=v,old
                    break
                w,g=lin[k]
                v^=w
                old^=g
            else:
                new.append(old)
        v=project(c)
        while v:
            k=v.bit_length()
            if k not in lin:
                return None
            w,g=lin[k]
            v^=w
            x^=g
        if not lin:
            return x,new
        basis=new


def process(n,table,long):
    p=n//(4 if long else 2)
    assert len(table)==len(set(table))
    both=set(table)|{(t,s) for s,t in table}
    if not long:
        assert both==set(table)
    counts=Counter()
    for s,t in sorted(both):
        assert 0<s<1<<n and 0<t<1<<n and s&t&1
        assert s^star(s,n)==t^star(t,n)==ones(n)
        assert product(s,t)^product(ones(n),s&t)==((n//2%2)<<(n-1))
        result=parity(n,s,t)
        if result is None:
            continue
        base,dirs=result
        assert not any(s==ones(n)//(1+(1<<d)) or t==ones(n)//(1+(1<<d))
                       for d in range(1,n//2+1) if n%(2*d)==0)
        counts['masks16']+=1
        counts['dim'+str(len(dirs))]+=1
        counts['normalized16']+=1<<len(dirs)
        check_parity(n,s,t,base)
        for b in dirs:
            check_parity(n,s,t,base^b)
        nxt=refine(n,s,t,base,dirs)
        if nxt is None:
            continue
        x,free=nxt
        if len(free)>15:
            raise ValueError((n,hex(s),hex(t),len(free),len(dirs)))
        for i in range(1<<len(free)):
            if i:
                x^=free[(i&-i).bit_length()-1]
            values=check_parity(n,s,t,x)
            val=gcd(*values)
            if val%32:
                continue
            counts['normalized32']+=1
            counts['normalized64']+=int(val%64==0)
            counts['normalized128']+=int(val%128==0)
            counts['normalizedExact']+=int(val==0)
            if long:
                _,a,b,_,_=exceptional(p//4)
                assert (s,t) in ((a,b),(b,a))
                q=p//4
                assert all(c==(32*(-1)**(d//4)*(q-d//4) if d%4==0 and d<4*q else 0)
                           for d,c in enumerate(values,1))
            elif p>=29:
                assert (ones(p-1)|(1<<p)) in (s,t)
    counts['orderedMasks']=len(both)
    print(n,'nonregular' if long else 'all',dict(counts),flush=True)
    return counts


def run(p,exe):
    low=process(2*p,smaller(p,exe),False)
    high=process(4*p,larger(p),True)
    totals={}
    for v in (16,32,64,128,'Exact'):
        reg=(4*low['orderedMasks']*(1<<p) if v==16 else
             4*low['normalized'+str('Exact' if v=='Exact' else v//2)])
        totals[str(v)]=8*reg+4*high['normalized'+str(v)]
    print(4*p,'totals',totals,flush=True)
    return dict(prime=p,low=low,high=high,totals=totals)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--binary',type=Path)
    ap.add_argument('--publish',action='store_true')
    args=ap.parse_args()
    rows=[run(p,args.binary) for p in (5,13,29,37,41,53,61)]
    f=C/'modular.json'
    if args.publish:
        f.write_text(json.dumps(rows,sort_keys=True,indent=2)+'\n')
    assert rows==json.loads(f.read_text())
