"""Reconstruct the sharp outside-count bound from the seed and the 40 poses.

Run check.py first to verify the pose list. No 700-coordinate code is read.
"""
import argparse
from collections import Counter,defaultdict
from functools import cache
from itertools import permutations,product,combinations
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from check import (DATA,P,ALL,ball,bits,digits,independent,pack,points,
                   recover,reflected,require)

SEED=json.loads(DATA.read_text())
CERT=json.loads((HERE/'certificate.json').read_text())
C,a,b,mate=recover(SEED)
R=a+b
X=SEED['X']
N=[x for x in X if not (ball(x)&bits(SEED['PH']+SEED['PV']))]
O=list(set(X)-set(N))
even,odd=bits(N),bits(O)
E={x for x in range(P) if not (ball(x)&odd)}
F={x for x in range(P) if not (ball(x)&even)}
require(len(N)==322 and len(O)==45 and (len(E),len(F))==(9780,104)
        and not (E&F),'parity sets')
axes=list(permutations(range(5)))
edges=[(i,j) for i,j in enumerate(mate) if i<j]


def spec(S):
    return sum(x in E for x in S),sum(x in F for x in S)


def linear(v,x):
    y=digits(x)
    return pack((1 if j>0 else -1)*y[abs(j)-1] for j in v)


def compose(v,w):
    return tuple((1 if x>0 else -1)*w[abs(x)-1] for x in v)


def overlap():
    """Right cosets only. The target set F need not have any symmetries."""
    all_maps={tuple((-1 if z>>i&1 else 1)*ax for i,ax in enumerate(perm))
              for perm in permutations(range(1,6)) for z in range(32)}
    rot=(-2,-3,-4,-5,1)
    sym=[(1,2,3,4,5)]
    for _ in range(4):
        sym.append(compose(sym[-1],rot))
    def add(x,y):
        return pack(t+s for t,s in zip(digits(x),digits(y),strict=True))
    def neg(x):
        return pack(-s for s in digits(x))
    trans=pack((2,2,2,2,0))
    require({add(trans,linear(rot,x)) for x in C}==set(C)
            and len(set(sym))==5 and compose(sym[-1],rot)==sym[0],'input rotations')
    low=[[add(i,j) for j in range(49)] for i in range(49)]
    high=[[49*add(i,j) for j in range(343)] for i in range(343)]
    targets=[(y%49,y//49) for y in F]
    hist=Counter()
    choices={34:set(map(reflected,C)),37:set(C)}
    while all_maps:
        v=min(all_maps)
        orbit={compose(v,w) for w in sym}
        require(len(orbit)==5 and orbit<=all_maps,'right cosets')
        all_maps-=orbit
        scores=[0]*P
        for x in C:
            u=neg(linear(v,x))
            lo,hi=low[u%49],high[u//49]
            for i,j in targets:
                scores[lo[i]+hi[j]]+=1
        for t,h in enumerate(scores):
            if h>=22:
                hist[h]+=5
            if h>22:
                require(h in choices and {add(linear(v,x),t) for x in C}==choices[h],
                        'unclassified large odd overlap')
    require(hist==Counter({22:20,34:5,37:5}),'tail')
    return sorted(map(list,hist.items()))


def completions():
    for w in product(range(3),repeat=5):
        V=[]
        for i,(x,y) in enumerate(edges):
            V.extend((b[x] if w[i]==1 else a[x],b[y] if w[i]==2 else a[y]))
        yield tuple(sorted(V))


fills=list(completions())


def inverse(index,t):
    pi=axes[index//32]
    offset=digits(t)
    @cache
    def transform(x):
        z=[0]*5
        for i,d in enumerate(digits(x)):
            z[pi[i]]=(d-offset[i])*(-1 if index>>i&1 else 1)
        return pack(z)
    return transform


def masks():
    """All completions of C and all transported auxiliary codes."""
    def mask(T):
        return sum(1<<R.index(x) for x in T)
    pairs={}
    for p,q in combinations(fills,2):
        common=set(p)&set(q)
        if len(common)!=2:
            continue
        H,V=sorted(set(p)-common),sorted(set(q)-common)
        m,n=mask(H),mask(V)
        # Distinct completions can have the same difference pair. Retain
        # the two common endpoints as part of the key, including the
        # three possibilities when the omitted edges are mates.
        pairs[m,n,mask(common)]=(sorted(common),H,V)
    require(len(pairs)==760,'unordered completion pairs')
    require(len({(m,n) for m,n,_ in pairs})==680,'difference patterns')
    ys={}
    for ix,(i,t,_) in enumerate(CERT['eligible']):
        inv=inverse(i,t)
        fixed=list(map(inv,C))
        for j,S in enumerate(fills):
            value=tuple(sorted(fixed+list(map(inv,S))))
            ys.setdefault(value,(ix,j))
    return pairs,ys


@cache
def close_mask(x):
    s=ball(x)
    return sum(1<<i for i,r in enumerate(R) if s>>r&1)


def successes(pairs,ys):
    for y in ys:
        forbidden=[0]*20
        for x in y:
            h=close_mask(x)
            for i in points(h):
                forbidden[i]|=h
        for m,n,p in pairs:
            if all(not (forbidden[i]&n) for i in points(m)):
                yield (*pairs[m,n,p],y)


def bilinear(q,p):
    return q[0]*p[1]+q[1]*p[0]


def score(f,g):
    B,H,Y=f
    D,K,Z=g
    return bilinear(B,D)+bilinear(H,Z)+bilinear(Y,K)


def counts():
    require(all(spec([x])==spec([y]) for x,y in zip(a,b,strict=True)),'same colors')
    pairs,ys=masks()
    print('trial counts',len(pairs),len(ys),flush=True)
    results=Counter()
    optimal=None
    distributions=Counter()
    for common,H,V,y in successes(pairs,ys):
        for reflect in (0,1):
            def apply(q):
                return list(map(reflected,q)) if reflect else q
            base=apply(C+common)
            h,w=apply(H),apply(V)
            aux=apply(y)
            require(spec(h)==spec(w),'transversal types')
            label=spec(base),spec(h),spec(aux)
            if label==((320,39),(2,6),(212,2)) and optimal is None:
                optimal=dict(extra=sorted(set(base)-set(C)),H=h,V=w,
                             pose=ys[y][0],completion=ys[y][1])
            results[label]+=1
            z=bits(h+w)
            distributions[sum(not (ball(x)&z) for x in aux)]+=1
    scores={}
    for (bb,h,y),cnt in results.items():
        u,v=scores.get((bb,h),(0,0))
        scores[bb,h]=(max(u,y[0]),max(v,y[1]))
    table=[(bb,h,y) for (bb,h),y in sorted(scores.items(),reverse=True)]
    require(sum(results.values())==340,'accepted triples over both cores')
    require(len(table)==4 and len(results)==28,'profile counts')
    require(max(score(s,t) for s,t in product(table,repeat=2))==27512,'bound')
    require(optimal is not None,'attainment')
    idx,shift,_=CERT['eligible'][optimal['pose']]
    aux=list(map(inverse(idx,shift),C+list(fills[optimal['completion']])))
    h,w=optimal['H'],optimal['V']
    base=C+optimal['extra']
    require(len(base)==359 and independent(base+h) and independent(base+w)
            and len(aux)==367 and independent(aux),'attaining sets')
    require(set(base)==set(C)|{a[6],a[8]} and set(h)=={b[0],b[1],a[2],a[3],a[4],a[5],a[7],b[9]}
            and set(w)=={a[0],a[1],b[2],b[3],b[4],b[5],b[7],a[9]},'printed endpoints')
    def printed(x):
        j,k,l,m,n=digits(x)
        return pack((4-j,-m,2+k,5+n,4-l))
    require(set(map(printed,aux))==(set(X)-{a[4],a[8]})|{b[4],b[8]} and
            spec(aux)==(212,2),'printed auxiliary')
    hh,ww=bits(h),bits(w)
    tags=[(bool(ball(x)&hh),bool(ball(x)&ww)) for x in aux]
    require((True,True) not in tags,'attaining admissibility')
    D=[x for x in aux if ball(x)&hh]
    A=[x for x in aux if ball(x)&ww]
    U=[x for x in aux if not (ball(x)&(hh|ww))]
    blocks=[(base,base),(h,D),(w,A),(h,U),(D,w),(A,h),(U,h)]
    words={p for l,r in blocks for p in product(l,r)}
    require(len(words)==134753 and sum((x in E and y in F) or (x in F and y in E)
                                     for x,y in words)==27512,'literal count')
    # The translated-cube check requires disjoint occupancy of all 2^10 cells.
    @cache
    def cells(x):
        return bits(pack(a+b for a,b in zip(digits(x),e,strict=True))
                    for e in product((0,1),repeat=5))
    columns=defaultdict(int)
    for x,y in words:
        z=cells(y)
        require(not (columns[x]&z),'second block collision')
        columns[x]|=z
    used=defaultdict(int)
    for x,slots in columns.items():
        for d in points(cells(x)):
            require(not (used[d]&slots),'cube collision')
            used[d]|=slots
    require(sum(u.bit_count() for u in used.values())==1024*134753,'volume')
    return dict(pairs=len(pairs),difference_patterns=len({(m,n) for m,n,_ in pairs}),
                auxiliaries=len(ys),accepted_unordered=sum(results.values()),
                distinct=len(results),neutral=sorted(map(list,distributions.items())),
                profiles=table,max_outside=27512,example=optimal)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--record',action='store_true')
    args=p.parse_args()
    r=counts()
    r['odd_tail']=overlap()
    path=HERE/'outside.json'
    report=json.dumps(r,indent=2)+'\n'
    if args.record:
        path.write_text(report)
    else:
        require(json.loads(path.read_text())==json.loads(report),'output mismatch')
    print('PASS',r['max_outside'],'outside,',r['accepted_unordered'],'oriented cases')
