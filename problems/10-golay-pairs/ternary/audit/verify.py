"""Independent test of all joint sign vectors and short spans. Run with python3 -B verify.py."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import gcd
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
FILES = ['ternary/'+p for p in ('catalog.py','squares.py','channels.py','pairs.tsv','first.cpp','second.cpp')]
WEIGHTS = (4,5,8,9,10,13,16,17)
if not __debug__: raise SystemExit('Assertions required')

@cache
def member(path):
    return (ROOT / path).read_text()

def hitset(log):
    hits = [tuple(tuple(map(int,s.split())) for s in line[4:].split(' / '))
            for line in log.splitlines() if line.startswith('hit ')]
    assert len(hits)==len(set(hits))
    return set(hits)

def record(name,w):
    return member(f'ternary/records/{name}-{w}.txt')

def reverse(x):
    return {max(x)-i:v for i,v in x.items()}

def signature(x,y):
    def code(row,alt):
        return ''.join({1:'+',-1:'-',0:'0'}[row.get(i,0)*row[0]*(-1)**(i*alt)]
                       for i in range(max(row)+1))
    return min(tuple(sorted((code(a,t),code(b,t))))
               for a,b,t in product([x,reverse(x)],[y,reverse(y)],[0,1]))

def signings(x,y):
    # Assign all signs jointly, fixing the + signs at 0. Test every ordinary lag.
    edges = defaultdict(list)
    for offset,sites in [(0,x),(len(x),y)]:
        for i,j in combinations(range(len(sites)),2):
            edges[sites[j]-sites[i]].append(((1<<i)|(1<<j))<<offset)
    E = sorted(edges.values(),key=len)
    for mask in range(0,1<<(len(x)+len(y)),2):
        if mask>>len(x)&1: continue
        if all(sum((mask&e).bit_count()&1 for e in group)*2==len(group) for group in E):
            signs = [(-1)**(mask>>i&1) for i in range(len(x)+len(y))]
            yield dict(zip(x,signs)),dict(zip(y,signs[len(x):]))

def mul(a,b,star=False):
    z = Counter()
    for i,j in product(a,b): z[i-j if star else i+j] += a[i]*b[j]
    return {k:v for k,v in z.items() if v}

def squares(a,b):
    if len(a)!=len(b): return
    m = len(a)
    for x,y in product((a,reverse(a)),(b,reverse(b))):
        f,g = mul(x,x,True),mul(x,y)
        assert f.pop(0)==m
        f = {k-min(f):v for k,v in f.items()}
        if any(abs(v)>1 for v in (*f.values(),*g.values())): continue
        assert gcd(*f,*g)==1 and f==reverse(f) and max(f)==max(g)
        norm = Counter(mul(f,f,True))
        norm.update(mul(g,g,True))
        assert norm==Counter({0:m*m})
        yield signature(f,g)

def brute(D):
    # Encode ordinary autocorrelation as multiplication at z=128.
    # All coefficients of a two-row norm are bounded by 2*(D+1) < 128.
    assert 2*(D+1)<128
    found = set()
    aligned = Counter()
    for d in range(1,D+1):
        def rows(last):
            for middle in product((0,1,-1),repeat=d-1):
                a = (1,)+middle+(last,)
                weight = len(a)-a.count(0)
                key = sum(v<<(7*i) for i,v in enumerate(a))*sum(v<<(7*(d-i)) for i,v in enumerate(a))
                yield key-(weight<<(7*d)),a
        table = defaultdict(list)
        for key,a in rows(1): table[key].append(a)
        for key,b in rows(-1):
            for a in table.get(-key,()):
                x,y = ({i:v for i,v in enumerate(row) if v} for row in (a,b))
                w=len(x)+len(y)
                if w>19 or gcd(*x,*y)>1: continue
                if x.keys() in [y.keys(),reverse(y).keys()]:
                    aligned[w]+=1
                    continue
                found.add(signature(x,y))
    print('Direct scan, span <=',D,'unaligned classes',len(found),'aligned signings',dict(aligned))
    assert aligned[4]==1 and aligned[8]>0
    return found

def check():
    core=member('ternary/ternary.tex')
    listed=member('ternary/pairs.tsv').splitlines()[1:]
    codes={}
    for i,line in enumerate(listed,1):
        w,n,x,y,t=line.split('\t')
        assert int(n)==len(x)==len(y) and (x,y) not in codes
        codes[x,y]=(int(w),int(t),i)
    signed=set()
    balanced=defaultdict(set)
    keep=defaultdict(set)
    print('weight first second supports signings lengths')
    for w in WEIGHTS:
        logs=[record(name,w) for name in ('first','second')]
        hits=hitset(logs[0])
        assert hits==hitset(logs[1])
        assert f'partition 0 1 boundary ' in logs[1]
        calls=[]
        for log in logs:
            tail=log.splitlines()[-1].split()
            assert int(tail[1])==w and int(tail[tail.index('records')+1])==len(hits)
            last=list(map(int,log.splitlines()[-2].split()[1:]))
            assert last[0]==w and last[-1]>=len(hits)
            calls.append(last[-3])
        cnt=0
        lengths=[]
        for x,y in sorted(hits):
            assert x<y and x[0]==y[0]==0 and x[-1]==y[-1] and len(x)+len(y)==w and gcd(*x,*y)==1
            for s in x,y:
                assert tuple(sorted(set(s)))==s and s<=tuple(s[-1]-i for i in s[::-1])
            ss=list(signings(x,y))
            code,={signature(a,b) for a,b in ss}
            wt,num,i=codes[code]
            assert wt==w and num==len(ss) and code not in signed
            cnt+=num
            signed.add(code)
            lengths.append(x[-1]+1)
            if w in (8,10,16) and len(x)==len(y):
                balanced[w].add(i)
                for a,b in ss: keep[i].update(squares(a,b))
        line='&'.join(map(str,[w,*calls,len(hits),cnt]))
        assert line+'\\\\' in core.replace('\\,','')
        print(w,*calls,len(hits),cnt,sorted(lengths))
    assert signed==set(codes) and len(signed)==44
    print('Balanced indices', {w: sorted(i) for w,i in balanced.items()})
    good={i:sorted(c) for i,c in keep.items() if c}
    print('Symmetric outputs',good)
    assert {i:len(v) for i,v in good.items()}=={2:1,10:2}
    assert good[2][0] in codes and len(good[2][0][0])==17
    printed=re.findall(r'\\texttt\{([+\-0]+)\}',core)
    printed=[v for v in printed if len(v)>=27]
    assert len(printed)==10
    pairs=list(zip(printed[::2],printed[1::2]))
    assert set(pairs[:3])=={c for c in signed if len(c[0])>23}
    assert set(pairs[3:])==set(good[10])
    assert brute(11)=={c for c in signed if len(c[0])<=12}
    print('All independent lag, sign, record, symmetry and sample checks passed.')

if __name__=='__main__': check()
