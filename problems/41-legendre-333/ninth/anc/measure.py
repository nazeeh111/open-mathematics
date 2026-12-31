"""Verify the ranks, measurement counts and optimality statements over F_11.

Run exception.py to check the arithmetic exclusions. This program uses
only the indices of those exclusions and the explicit remaining list.
"""
from array import array
from collections import Counter,defaultdict
from itertools import product
from math import gcd
from pathlib import Path
import exception as E
if not __debug__:raise RuntimeError('Enable assertions.')
HERE=Path(__file__).resolve().parent
P=1331
F=[1,7,5,5,5,7,1]
units=[k for k in range(1,167)if gcd(k,333)==1]
def absolute(i):return min(i%333,-i%333)
heads=[k for k in units if k==min(absolute(k*11**t)for t in range(3))]
assert len(units)==108 and len(heads)==36

def read():
    # A is normalized by a common affine map. For the actual
    # measurements we put *back* all 108 index scalings up to reversal.
    raw=E.placements()
    labs=list(E.ninth.classes())
    normalized=[]
    for u,j in raw.items():
        orb=E.orbit(u)
        assert len(orb)==3 and all(raw[v]==j for v in orb)
        if u==min(orb):normalized.append((labs[j][0],u,j))
    assert len(normalized)==3520
    normalized.sort()
    checked=E.archive(HERE/'order111.json.xz')['cases']
    rejected={q[0]for q in checked}
    assert len(rejected)==len(checked)
    last=set()
    for j,w in E.archive(HERE/'remaining.json'):
        v=tuple(zip(w[::2],w[1::2]))
        assert raw[v]==j and j not in rejected and v==min(E.orbit(v))
        last.add(v)
    return normalized,rejected,last

def tables():
    # In the six-dimensional ring modulo 121 represent a real element
    # modulo 11 by the three digits of a+b*s+c*s^2, s=z+1/z.
    root,mul=E.lifted_root(11,F)
    one=root[0]
    s=[(a+b)%121 for a,b in zip(root[1],root[332])]
    t=mul(s,s)
    assert all((x+7*y+2*z+2*w)%11==0 for x,y,z,w in zip(mul(t,s),t,s,one))
    code={tuple((a*i+b*j+c*k)%11 for i,j,k in zip(one,s,t)):a+11*b+121*c
          for a,b,c in product(range(11),repeat=3)}
    assert len(code)==P
    traces=[[(a+b)%121 for a,b in zip(root[h],root[-h-1])]for h in range(333)]
    assert traces[1]==s and traces[0]==[2,0,0,0,0,0]
    return traces,code

def spectrum(u,traces,code):
    distances=Counter()
    for i,(j,s)in enumerate(u):
        for k,t in u[:i]:distances[absolute(j-k)]+=s*t
    row=array('H',[0])
    repeated=[]
    for h in range(1,167):
        parts=[(a,traces[h*l%333])for l,a in distances.items() if a]
        v=[(8*(i==0)+sum(a*T[i]for a,T in parts))%121 for i in range(6)]
        n=code[tuple(a%11 for a in v)]
        # If X has power 4 modulo 11 then Y vanishes in the residue
        # field. A solution would force exact power 334 modulo 121.
        if n==4 and v==[334%121]+[0]*5:repeated.append(h)
        row.append(n)
    return row,repeated

def value(book,i,h):
    r,k=divmod(i,108)
    return book[r][absolute(units[k]*h)]

def channel(book,h):
    ix=[absolute(r*h)for r in units]
    return array('H',(r[j]for r in book for j in ix))

def lower_three(book):
    # One collision suffices to rule out each fixed triple of probes.
    # Only equal first and second readings can cause a collision.
    first=channel(book,1)
    witness=first[0]
    ids=[i for i,a in enumerate(first)if a==witness]
    assert len(ids)>1
    for h in heads[1:]:
        assert len({value(book,i,h)for i in ids})<len(ids)
    print('A first value unsplittable by any second probe',witness,'size',len(ids),flush=True)
    total=0
    for j,h in enumerate(heads[1:-1],1):
        pending=set(heads[j+1:])
        count=len(pending)
        origin=array('i',[-1])*(P*P)
        more={}
        for i,(x,y)in enumerate(zip(first,channel(book,h))):
            key=x*P+y
            a=origin[key]
            if a<0:
                origin[key]=i
                continue
            prior=more.setdefault(key,[a])
            for k in prior:
                pending={t for t in pending if value(book,k,t)!=value(book,i,t)}
                if not pending:break
            if not pending:break
            prior.append(i)
        assert not pending,(h,pending)
        total+=count
    assert total==595
    print('All triples ruled out in',total,'tests',flush=True)

def upper_four(book):
    # Start with probes 1 and 2. Only store buckets larger than one.
    first=channel(book,1)
    initial=array('i',[-1])*(P*P)
    groups={}
    for i,(a,b)in enumerate(zip(first,channel(book,2))):
        key=a*P+b
        t=initial[key]
        if t<0:initial[key]=i
        else:groups.setdefault(key,[t]).append(i)
    hist=Counter(len(v)for v in groups.values())
    hist[1]=len(first)-sum(len(v)for v in groups.values())
    print('Two readings on the original list',sorted(hist.items()),flush=True)
    choices=Counter()
    for ids in groups.values():
        assert len({(value(book,i,4),value(book,i,8))for i in ids})==len(ids)
        t=next(h for h in (4,5)if len({value(book,i,h)for i in ids})==len(ids))
        choices[t]+=1
    assert sum(hist.values())==341857 and choices==Counter({4:35647,5:30})
    print('Adaptive third probes',sorted(choices.items()),flush=True)
    print('Four fixed probes separate',len(first),'classes',flush=True)

def smaller(book):
    first=channel(book,1)
    groups=defaultdict(list)
    for i,x in enumerate(first):groups[x].append(i)
    sizes=Counter(len(g)for g in groups.values())
    assert len(groups)<len(first)
    choices=Counter()
    for ids in groups.values():
        if len(ids)<2:continue
        k=next(h for h in (2,4,5) if len({value(book,i,h)for i in ids})==len(ids))
        choices[k]+=1
    second=channel(book,2)
    assert len(set(zip(first,second,channel(book,4))))==len(first)
    best=max(len(set(zip(first,channel(book,h)))) for h in heads[1:])
    assert best<len(first)
    print('Classes',len(first),'first values',len(groups),'largest bucket',max(sizes),
          'best fixed pair',best,'adaptive second',sorted(choices.items()),flush=True)
    print('Frequencies 1 and 2 give',len(set(zip(first,second))),'distinct pairs')
    return groups,best,choices

def run():
    raw,bad,survive=read()
    T,codes=tables()
    A=[];B=[];C=[]
    tags=Counter();zeros=Counter();repeat=[]
    for k,u,j in raw:
        spec,x=spectrum(u,T,codes)
        if x:repeat.append((j,x))
        assert 0 not in spec[1:]
        A.append(spec)
        if j in bad:continue
        B.append(spec)
        if u not in survive:continue
        C.append(spec);tags[k+1]+=1
        assert 0 not in spec[1:] and 4 not in spec[1:]
        hits=[t for t in range(1,167)if spec[t]==2]
        assert all(gcd(h,333)==1 for h in hits)
        if hits:assert hits==sorted(absolute(hits[0]*11**k) for k in range(3))
        zeros[len(hits)]+=1
    assert len(A)==3520 and len(B)==232 and len(C)==len(survive)==132
    assert zeros==Counter({0:128,3:4})
    assert tags==Counter({1:10,2:6,5:19,7:30,8:10,13:32,14:25})
    print('Normalized placements',len(A),len(B),len(C),'by margin',sorted(tags.items()),flush=True)
    print('Frequencies of power 2 up to sign',sorted(zeros.items()))
    assert not repeat
    print('No tested nonzero frequency has power 334 modulo 121.')
    for name,book in [('initial',A),('after order 111',B),('final',C)]:
        vals=Counter(channel(book,1))
        print(name,'missing',sorted(set(range(P))-set(vals)),'value 4',vals[4],flush=True)
    upper_four(A)
    lower_three(A)
    middle,b,c=smaller(B)
    assert len(middle)==1330 and b==24928 and c==Counter({2:1218,4:76,5:36})
    end,b,c=smaller(C)
    assert b==14220 and c==Counter({2:1289,4:40})
    assert len(end)==1329 and 0 not in end and 4 not in end
    print('All rank and measurement tests passed.',flush=True)

if __name__=='__main__':run()
