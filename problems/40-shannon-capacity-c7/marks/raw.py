"""Read Mira's numerical data without importing any upstream software.

Exponents in the polynomials count fixed five-letter groups. Evaluating
at z = t^(-5) gives the weight at rate t.
"""
import ast
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import chain, product, combinations
import json
from math import comb, prod
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from verify import SEED, check, factor, physical, histogram, convolution, separated_rows
from verify import check_ten, ten_words

STANDARD = 3258849407268533348890148094957
DEN = 10**30
PREFIX = 'mira/notes/combinatorics/shannon-capacity/code/'
X002 = 'dec7/updates/2026-12-07/certificate.json'
DIRECTIONS = (1,2,3,4,5,6,7,8,9)
UNIT = {0:1}


def plus(terms):
    out=Counter()
    for t in terms:out.update(t)
    return {a:n for a,n in out.items() if n}


def times(*args):
    m=UNIT
    for t in args:
        z=Counter()
        for j,n in t.items():
            for k,v in m.items():z[j+k]+=n*v
        m=z
    return dict(m)


def mass(poly,k,a=STANDARD,b=DEN):
    check(all(0<=j<=k and v>0 for j,v in poly.items()),'weight coefficients')
    return sum(v*(b**j*a**(k-j))**5 for j,v in poly.items())


def read_inputs(directory):
    pins=json.loads((ROOT/'sources.json').read_text())
    def get(name):
        q=(directory/name).read_bytes()
        check(sha256(q).hexdigest()==pins[name],'SHA-256 '+name)
        return q
    layout,raw=[json.loads(get(PREFIX+s+'.json')) for s in ('layout','sides')]
    base=json.loads(get(X002))['factors']
    # Only the literal tables of strings and the base indices are data.
    # No function, import or expression from this file is executed.
    tables={}
    for v in ast.parse(get(PREFIX+'batches.py')).body:
        if not isinstance(v,ast.Assign):continue
        dest=v.targets[0].id
        if dest in {'RULE','LETTERS','FLIP','INDICES'}:
            tables[dest]=ast.literal_eval(v.value)
        if dest=='WORDS':
            words={}
            for k,u in zip(v.value.keys,v.value.values,strict=True):
                check(isinstance(u,ast.Call) and isinstance(u.func,ast.Attribute)
                      and u.func.attr=='split' and not u.args and not u.keywords,'word data')
                words[ast.literal_eval(k)]=ast.literal_eval(u.func.value).split()
            tables[dest]=words
    return layout,raw,base,tables


def decode(raw,base):
    z=(set(SEED[1])-{4092,15643})|{6494,15685}
    fs=[*SEED,factor(z),*map(factor,base)]
    for index,*changes in raw['factors']:
        check(-1<=index<len(fs) and len(set(changes))==len(changes),'factor instruction')
        before=() if index==-1 else fs[index]
        fs.append(factor(set(before)^set(changes)))
    check(len(fs)==217,'factor count')
    for f in fs:physical(f)
    values=[[(i,)] for i in range(len(fs)+1)]
    for terms in raw['rules']:
        out=[]
        for r in terms:
            check(r and all(0<=x<len(values) for x in r),'product address')
            out.extend(tuple(chain.from_iterable(x)) for x in product(*(values[i] for i in r)))
        values.append(out)
    codes={k:values[i] for k,i in enumerate(raw['roots'],3)}
    check(list(map(len,codes.values()))==[25,88,254,745,2062,5110,9786],'physical rows')
    return fs,codes


def physical_books(fs,codes):
    """Convolve possible neighbourhood parities directly as subsets of F_2."""
    @cache
    def gap(i,j):
        return max(i,j)<len(fs) and not (physical(fs[i])[0] & physical(fs[j])[1])
    hist=list(map(histogram,fs))+[(0,0,0,1)]
    ten,ext=check_ten(ten_words())
    check((ten,ext)==(134753,27512),'ten letters')
    out={2:({2:ten-ext},{2:ext})}
    for k,rows in codes.items():
        check(all(len(r)==k for r in rows),'book widths')
        separated_rows(rows,gap)
        totals=[Counter(),Counter()]
        for r in rows:
            h=(0,1,0,0)
            for i in r:h=convolution(h,hist[i])
            fixed=k-r.count(len(fs))
            totals[0][fixed]+=h[1]+h[3]
            totals[1][fixed]+=h[0]+h[2]
        out[k]=tuple(plus([p]) for p in totals)
    print('side products',sum(map(len,codes.values())),'pairs',
          sum(comb(len(r),2) for r in codes.values()),flush=True)
    return out


def frame_tables(fs,tables):
    """Build all eleven labels and recompute every cross relation at each join.

    Each element has a histogram of four polynomials, one for each possible
    set of contact parities with the full auxiliary product.
    """
    keys=sorted(tables['atoms'])
    flip=tables['flip']
    check(all(flip[flip[x]]==x for x in keys),'flip')
    rule=tables['binary']
    atoms=tables['atoms']
    check(all(v and all(type(i) is int and 0<=i<len(fs) for i in v) for v in atoms.values()),
          'base groups')
    check(all(v and all(len(w)==2 for w in v) for v in rule.values()),'binary rules')
    check(set(atoms)==set(rule)==set(keys),'labels')
    def gap(i,j):
        return not (physical(fs[i])[0]&physical(fs[j])[1])
    for seq in atoms.values():
        check(all(gap(i,j) for i,j in combinations(seq,2)),'initial union')
    edges={(x,y) for x in keys for y in keys if all(
        gap(i,j) for i in atoms[x] for j in atoms[y])}
    bins={x:tuple(plus({1:histogram(fs[i])[j]} for i in seq) for j in range(4))
          for x,seq in atoms.items()}
    seed=(edges,bins)
    rotated=({(x,y) for x in keys for y in keys if (flip[x],flip[y]) in edges},
             {x:bins[flip[x]] for x in keys})
    def merge(l,r):
        eg,p=l
        eh,q=r
        links=lambda a,b: (a[0],b[0]) in eg or (a[1],b[1]) in eh
        for rows in rule.values():
            check(all(links(a,b) for a,b in combinations(rows,2)),'joint union')
        allowed={(x,y) for x in keys for y in keys if all(
            links(i,j) for i in rule[x] for j in rule[y])}
        left={**p,'*':({},{},{},UNIT)}
        out={}
        for x,rows in rule.items():
            counts=[Counter() for j in range(4)]
            for a,b in rows:
                for i,s in enumerate(left[a]):
                    for j,t in enumerate(q[b]):
                        mask=sum(1<<v for v in {u^z for u in range(2) for z in range(2)
                                                if (i>>u)&(j>>z)&1})
                        counts[mask].update(times(s,t))
            out[x]=tuple(plus([d]) for d in counts)
        return allowed,out
    frames={1:seed}
    for k in range(2,8):frames[k]=merge(frames[k-1],rotated)
    pair=merge(rotated,seed)
    frames[8]=merge(frames[6],pair)
    frames[9]=merge(frames[6],merge(pair,seed))
    return frames


def required(layout):
    return ({tuple(r[1:]) for r in layout['left']}|{tuple(r[2:]) for r in layout['right']}
            |{(k,)*4 for k in DIRECTIONS})


def list_books(frames,words,batches):
    result={}
    for widths in sorted(batches):
        rows=words[len(widths)]
        check(all(len(r)==len(widths) for r in rows),'list length')
        check(all(any((x,y) in frames[k][0] for k,x,y in zip(widths,r,s,strict=True))
                  for r,s in combinations(rows,2)),'list pair')
        profile=defaultdict(Counter)
        for r in rows:
            parts=[]
            for k,t in zip(widths,r,strict=True):
                v=frames[k][1][t]
                parts.append([(role,plus([v[i],v[j]])) for role,i,j in ((0,1,3),(1,0,2))])
            for options in product(*parts):
                roles,polys=zip(*options)
                profile[roles].update(times(*polys))
        result[widths]={q:plus([p]) for q,p in profile.items() if p}
    return result


if __name__=='__main__':
    layout,raw,base,tables=read_inputs(Path(sys.argv[1]))
    fs,rows=decode(raw,base)
    frames=frame_tables(fs,tables)
    j=list_books(frames,tables['WORDS'],required(layout))
    print('joint lists',len(j),'role patterns',sum(map(len,j.values())),flush=True)
    b=physical_books(fs,rows)
    print('flat P and Q polynomials',b,flush=True)
