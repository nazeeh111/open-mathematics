"""Check sign variants, weighted families and counts by polynomial degree."""
from pathlib import Path
from collections import Counter,defaultdict
from itertools import product
from math import gcd
from functools import cache
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import weighted
rec=ROOT/'records'
def poly(w): return sum((int(x)%2)<<i for i,x in enumerate(w))
def val(a):
    assert a
    return (a&-a).bit_length()-1
def strip(a): return a >> val(a)
def d(a): return a.bit_length()-1
def word(a,l=None):return format(a,'0%db'%((l or d(a)+1)))[::-1]
def reverse(a,l=None):return int(word(a,l),2)
def mul(a,b):
    c=0
    while b:
        c ^= a << val(b)
        b &= b-1
    return c
def div(a,b):
    assert b
    q=0
    while a and d(a)>=d(b):
        t=d(a)-d(b)
        q |= 1<<t
        a ^= b<<t
    return q,a
def direction(a,b):
    h=x=strip(poly(a))
    k=y=strip(poly(b))
    while k:h,k=k,div(h,k)[1]
    p,r=div(x,h)
    q,s=div(y,h)
    assert not r and not s and q==reverse(p)
    return word(p)
def lag(v):
    return tuple(sum(x*y for x,y in zip(v,v[i:])) for i in range(1,len(v)))
def neg(v):return tuple(-i for i in v)
def signs(v):
    sites=[i for i,x in enumerate(v) if x]
    assert sites[0]==0
    for s in product((1,-1),repeat=len(sites)-1):
        w=[0]*len(v)
        for i,x in zip(sites, (1,)+s):w[i]=x
        yield tuple(w)
def family_key(raw):
    front,back=raw.split(' rays / ')
    tag,n,*objects=front.split()
    bits=int(objects.pop(0)) if tag=='family' else 0
    assert int(n)==len(objects)
    rays=sorted(tuple([0]+list(map(int,s.split()))) for s in back.split(' / '))
    rows=[{},{}]
    for j,site in enumerate(objects):
        arm,ix,mag=map(int,site.split(':'))
        v=tuple((r[ix] if not arm%2 else 2*r[-1]-r[ix]) for r in rays)
        rows[arm//2][v]=mag*(-1 if bits>>j&1 else 1)
    assert {i for i,c in rows[0].items() if c%2}=={i for i,c in rows[1].items() if c%2}
    ends=tuple(2*r[-1] for r in rays)
    def can(w):
        def key(flip):
            sgn=1 if w[ends if flip else (0,0)]>0 else -1
            return tuple(sorted(((tuple(e-i for e,i in zip(ends,v)) if flip else v),sgn*m) for v,m in w.items()))
        return min(key(0),key(1))
    return tuple(rays),tuple(sorted(map(can,rows)))
def reps():
    letters={}
    classes=set()
    counts=Counter()
    for i,line in enumerate((ROOT.parent/'ternary/pairs.tsv').read_text().splitlines()[1:],1):
        weight,length,a,b,num=line.split()
        weight,num=int(weight),int(num)
        if weight not in [16,8]:continue
        rows=tuple(tuple({'+':1,'-':-1,'0':0}[c] for c in x) for x in (a,b))
        assert gcd(*(i for v in rows for i,c in enumerate(v) if c))==1
        assert not weighted.aligned(*rows)
        vals=defaultdict(list)
        for y in signs(rows[1]):vals[lag(y)].append(y)
        found=[(x,y) for x in signs(rows[0]) for y in vals[neg(lag(x))]]
        assert len(found)==num
        key=weighted.key(rows)
        assert all(weighted.key(xy)==key for xy in found) and key not in classes
        classes.add(key)
        counts[weight]+=len(found)
        letters[i]=rows
    print('Ternary support checks passed, normalized signings',counts)
    assert counts==Counter({8:2,16:38})
    direct={'1'}
    def directions(rows):
        x,y=rows
        return {direction(u,v) for a,b in [(x,y),(y,x)] for u in [a,a[::-1]] for v in [b,b[::-1]]}
    for xy in letters.values():direct.update(directions(xy))
    assert len(direct)==25
    budgets={(4*twos+9*threes+ones,ones+twos+threes,twos,threes) for twos,threes,ones in product(range(5),range(2),range(17)) if 4*twos+9*threes+ones in (8,16) and ones+twos+threes>=4 and twos+threes and ones+threes}
    assert {(n,a,b) for w,n,a,b in budgets}==set(weighted.budgets())
    nextid=45
    for w,n,a,b in sorted(budgets):
        file=rec/'weighted'/f'{n}-{a}-{b}'
        fa=file.with_suffix('.first');fb=file.with_suffix('.second')
        A,C=weighted.parse(fa,(n,a,b));B,D=weighted.parse(fb,(n,a,b))
        assert set(map(weighted.key,A))==set(map(weighted.key,B))
        cones1={family_key(x) for x in fa.read_text().splitlines() if x.startswith('family ')}
        cones2={family_key(x) for x in fb.read_text().splitlines() if x.startswith('cone ')}
        assert cones1==cones2
        keep=[xy for xy in A if not weighted.aligned(*xy)]
        print('Weighted',w,n,a,b,'signed classes',len(A),'family classes',len(cones1),'retained',len(keep))
        for xy in keep:
            assert directions(xy)<=direct
            letters[nextid]=xy;nextid+=1
    assert nextid==54
    weights16=set(range(18,33))|set(range(45,54))
    assert set(letters)==weights16|{2}
    assert all(abs(v[0])==abs(v[-1])==1 for i in weights16 for v in letters[i])
    print('Weight 16 endpoints unit on all 24 signed classes, longest span',max(len(x)-1 for x,y in letters.values()))
    changes=set();short=set()
    keys=Counter(); expected={}; count=0
    for row in (rec/'returns.txt').read_text().splitlines():
        kind,i,j,e,*rest=row.split()
        i,j,e=map(int,(i,j,e))
        if kind=='count':
            expected[i,j,e]=int(rest[-1]); continue
        flag,sa,sb=rest
        f,g=([ord(c)-69 for c in s] for s in (sa,sb))
        x,y=letters[i]
        if j:y=y[::-1]
        assert sum(t*t for t in f+g)==e and lag(f)==neg(lag(g)) and flag=='1'
        assert (f[0],g[0])>(0,0) and (f[-1] or g[-1])
        state=[0]*len(x)
        for h,(u,v) in enumerate(zip(f,g)):
            state=[(s+u*a+v*b)%4 for s,a,b in zip(state,x,y)]
            assert not state[0] and any(state)==(h+1<len(f))
            state=state[1:]+[0]
        if e<12:short.add((i,j))
        if e==20 and i not in (26,46,47):
            changes.add(direction(f,g[::-1]));count+=1
        keys[i,j,e]+=1
    assert keys==Counter(expected) and len(expected)==240
    assert short==set(product([26,46,47],[0,1]))
    assert count==196 and len(changes)==65 and {p[::-1] for p in changes}==changes
    union=direct|changes
    assert len(union)==77 and sorted((p,int(p in direct)) for p in union)==sorted((p,int(t)) for p,t in map(str.split,(rec/'directions.txt').read_text().splitlines()))
    print('First-return records checked',sum(keys.values()),'rows. Short witnesses',sorted(short),'accepted',count,'directions',len(direct),len(changes),len(union))
def count_parameters():
    words=[(w,int(t)) for w,t in map(str.split,(rec/'directions.txt').read_text().splitlines())]
    dirs=Counter()
    polyset=set()
    for w,t in words:
        deg=len(w)-1
        for k in range(1,168 if deg else 2):
            if k*deg>167 and 18*(1+167//k)<85:continue
            polyset.add(('0'*(k-1)).join(w))
            f=k*deg
            bounds=tuple(min(f,k*(84//(2*b))) for b in range(1,10,2))
            dirs[t,f,w.count('1')//2,bounds]+=1
    assert sum(dirs.values())==3145 and len(polyset)==3105
    byL=Counter(169-s-t for s in range(1,86) for t in range(1,86) if 169-s-t>=42)
    @cache
    def cardinality(x,lo):
        eq=included=unequal=0
        for L in range(lo,168):
            shifts=byL[L]
            if x>L:unequal+=2*shifts
            elif L+x>=2 and (L+x)%2==0:
                eq+=shifts
                if x==L:included+=shifts
        return eq,included,unequal
    eq=redundant=unequal=0
    for (one,f,a,pa),n in dirs.items():
        for (two,g,b,pb),r in dirs.items():
            if not (one or two):continue
            i,j,k=cardinality(f-g,max(42,pa[b],pb[a]))
            eq+=i*n*r;redundant+=j*n*r;unequal+=k*n*r
    print('Scale choices',sum(dirs.values()),'distinct polynomials',len(polyset),'equal exponents',eq,'including redundant e=h=L',redundant,'unequal exponents',unequal,'total',eq+unequal)
    assert eq-redundant==2194598730 and unequal==176812744 and redundant==3223072
    assert eq+unequal==2374634546
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    reps()
    count_parameters()
