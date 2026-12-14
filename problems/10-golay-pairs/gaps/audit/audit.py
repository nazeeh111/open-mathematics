"""Independent checks of the published tables without importing the search.
Run verify.py without -O. The constant is at the highest bit
in the ordinary finite systems. Mask sites have physical indices.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import re, json, sys

def positions(v):
    while v:
        i=v.bit_length()-1
        yield i
        v-=1<<i

@lru_cache(None)
def stride(B):
    # Construct toggles relative to an initial interval and square (1+z)D.
    y=B.bit_length()
    d=sum((1<<(y+i))+(1<<(y-1-i)) for i in positions(B))
    f=sum(1<<(2*j) for j in positions(d^(d<<1)))
    p=1
    for step in range(1,1<<14):
        p*=2
        if p>=1<<(4*y): p^=f
        assert p<1<<(4*y)
        if p==1: return step
    raise ValueError(B)

def agreement(m,B):
    assert 0<B<1<<(m-1)
    return sum(1<<(m+i if (B>>i)&1 else m-1-i) for i in range(m))

def constraints(S):
    # Each S edge gives two summands after reflecting its complementary edge.
    # Mod 4 of their integer sum constrains c_i = [X_i != X_(n-1-i)].
    top=1<<S.bit_length()
    yield top+1 # c_0=1 fixes the order of X,Y
    for h in range(S.bit_length()-1,0,-1):
        left=S&(S>>h)
        yield ((S<<h)^(S>>h))&S | (top if left.bit_count()%2 else 0)

def linear(words,S):
    """Return affine subspace (base, list of vectors), None if inconsistent.
    Eliminate in increasing physical index, then back-substitute all basis bits at once.
    """
    top=1<<S.bit_length()
    d={}
    free=S
    for word in words:
        while word:
            p=word&-word
            if p==top: return None
            if free&p:
                d[p]=word^p
                free^=p
                break
            word^=p^d[p]
    # Values are packed bitstrings for one linear expression; bit 0 is the offset.
    expr={top:1}
    for k,i in enumerate(positions(free)): expr[1<<i]=2<<k
    for p in sorted(d,reverse=True):
        v=0
        for i in positions(d[p]): v^=expr[1<<i]
        expr[p]=v
    ans=[0]*(1+free.bit_count())
    del expr[top]
    for key,word in expr.items():
        for i in positions(word): ans[i]|=key
    return ans

def span(basis):
    if basis is None: return []
    ans=[basis[0]]
    for v in basis[1:]:
        ans+=[a^v for a in ans]
    return ans

def colors(S): return span(linear(constraints(S),S))

def sign_rows(U,V):
    # The only surviving summands lie on same-c edges. Use their parity.
    S=U|V
    top=1<<S.bit_length()
    for h in range(S.bit_length()-1,0,-1):
        ends=((U<<h)&U)+((V<<h)&V)
        assert ends.bit_count()%2==0
        yield ends^(ends>>h)^(top if ends.bit_count()%4 else 0)

def along(U,V):
    return linear(sign_rows(U,V),U|V)

def unpack(S,U,m):
    V=S^U
    T=sorted(list(positions(U))+[2*m-1-i for i in positions(V)])
    assert len(T)==m and T[0]==0 and T[-1]<2*m-1
    h=1
    while h<m and T[h]==h: h+=1
    if m%h or T!=[i+(i//h)*h for i in range(m)]: return
    C=sum(1<<a for a,i in enumerate(T) if (U>>i)&1)
    return h,C

def descend(S,U,m,w,B):
    d=unpack(S,U,m)
    if not d: return
    h,C=d
    assert h<m and w%(2*h)==0 and m%2==0
    assert C.bit_count()==m//2 and C&1
    g=C.bit_length()-m//2
    if g:
        assert g<=2 and g<B.bit_length() and agreement(m//2,C>>(m//2))==C
    else:
        assert 1<h<=10 and h%2==0 and (m//h)%2==1
    return h,g

def grow(A,w,r):
    prefix=A&((1<<w)-1)
    for j in range(r):
        A=(A<<w)+prefix
    return A

def enumerate_small(sample_extensions=(), check_hits=False):
    packets=[json.loads(s) for s in Path('pinned/small.jsonl').read_text().splitlines()]
    histogram=Counter()
    agg=Counter()
    for y in range(1,6):
        counts=Counter()
        fam=[]
        checks=[]
        hits=defaultdict(set)
        for B in range(1<<(y-1),1<<y):
            w=stride(B)
            for m in range(y+1,max(5*w-y,52)+1):
                counts['finite_lengths']+=1
                S=agreement(m,B)
                for U in colors(S):
                    counts['finite_colours']+=1
                    if m>52 and descend(S,U,m,w,B):
                        counts['finite_regular']+=1
                        continue
                    A=along(U,S^U)
                    histogram[(len(A)-1 if A else -1)]+=1
                    if A and check_hits:
                        for pair in ordinary(A,S,U,m):
                            assert pair not in hits[(2*m,B)]
                            hits[(2*m,B)].add(pair)
            if y==1: continue
            for s in range(w):
                m=5*w+s+1-y
                S=agreement(m,B)
                parts=colors(S)
                for r in sample_extensions:
                    assert set(map(lambda U:grow(U,w,r),parts))==set(colors(agreement(m+r*w,B))), (B,m,r)
                for U in parts:
                    counts['families']+=1
                    if m%3==w%3==0: kind=['prime']
                    elif (d:=descend(S,U,m,w,B)):
                        kind=['regular',*d]
                        for r in sample_extensions:
                            assert descend(agreement(m+r*w,B),grow(U,w,r),m+r*w,w,B)==d
                    else:
                        assert m>52
                        kind=['transfer']
                        fam.append((B,w,s,U,S^U))
                    checks.append((B,s,*kind))
                    counts[kind[0]]+=1
        packet=packets[y-1]
        assert packet['gap']==y
        assert counts==packet['counts'], (counts,packet['counts'])
        assert sorted(checks)==sorted(tuple(c[:3] if c[2]=='transfer' else c) for c in packet['checks'])
        if check_hits:
            listing=[[n,B,len(pairs),*min(pairs)] for (n,B),pairs in sorted(hits.items())]
            assert listing==packet['survivors'],(listing,packet['survivors'])
            print('ordered pairs',y,[[n,B,len(p)] for (n,B),p in sorted(hits.items())],flush=True)
        print('gap',y,dict(counts),flush=True)
        agg.update(counts)
        yield y,fam
    print('aggregates',dict(agg),'sign dimensions including free gauges',sorted(histogram.items()),flush=True)

def autocorrelation(pair,B):
    x,y=pair
    n=len(x)
    assert n==len(y) and n%2==0
    m=n//2
    assert x[0]==y[0]
    assert sum(1<<i for i in range(n) if x[i]==y[i])==agreement(m,B)
    for h in range(1,n):
        assert sum(2*int(x[i]==x[i+h])+2*int(y[i]==y[i+h])-2 for i in range(n-h))==0

def witnesses():
    src=Path('pinned/SmallGaps.lean').read_text()
    claims=list(re.findall(r'Exists (\d+) (\d+) (\d+)',src))
    examples=list(re.findall(r'checked (\d+) (\d+) \(by decide',src))
    assert len(claims)==len(examples)==15
    packet=[entry for line in Path('pinned/small.jsonl').read_text().splitlines()
                       for entry in json.loads(line)['survivors']]
    for (m,y,B),(a,b),record in zip(claims,examples,packet):
        m,y,B=map(int,(m,y,B))
        assert y==B.bit_length() and record[:2]==[2*m,B]
        pair=tuple(''.join('-' if (int(v)>>i)&1 else '+' for i in range(2*m)) for v in (a,b))
        assert list(pair)==record[3:]
        autocorrelation(pair,B)
    print('verified directly',len(claims),'Lean witnesses',flush=True)

def ends(A,U,V,maxoffset=None):
    """Expand the affine space from both physical ends, checking every lag as
    soon as both endpoints are known. At each stage pivot on newly needed
    endpoint sites. No Walsh coefficients or independent character assignment.
    """
    L=(U|V).bit_length()-1
    frontier=[A[0]]
    unused=A[1:]
    for l in range(min(L,1+maxoffset) if maxoffset is not None else L):
        for i in (l,L-l):
            mask=1<<i
            for j,delta in enumerate(unused):
                if delta&mask:
                    unused.pop(j)
                    unused=[x^delta if x&mask else x for x in unused]
                    frontier+=[p^delta for p in frontier]
                    break
        h=L-l
        edges=((U>>h)&U)+((V>>h)&V)
        if edges:
            target=edges.bit_count()
            frontier=[p for p in frontier if 2*(((p>>h)^p)&edges).bit_count()==target]
            if not frontier:
                return [],l
    return frontier,None

def ordinary(A,S,U,m):
    n=2*m
    signs,_=ends(A,U,S^U)
    for p in signs:
        x=['?']*n
        y=['?']*n
        for i in positions(S):
            x[i]=y[i]='-' if (p>>i)&1 else '+'
            x[n-1-i]='-' if ((p^U)>>i)&1 else '+'
            y[n-1-i]='+' if x[n-1-i]=='-' else '-'
        assert '?' not in x+y
        a,b=''.join(x),''.join(y)
        autocorrelation((a,b),S>>m)
        yield a,b
        yield b,a

def claim_formula(m,y):
    """Formula used only for comparison."""
    assert (m-1)%(4*y)==0
    u=0
    for i in positions(agreement(m,(1<<y)-1)):
        j,r=divmod(i,y)
        bit=(1+r+j//2)%2 if r else j%4!=3 and i!=m+y-1
        if bit: u|=1<<i
    return u

def short(k,w,U,V,maximum,allow=False):
    A=along(U,V)
    if A:
        hits,l=ends(A,U,V,maximum-1)
        if hits:
            assert allow and k in (1,3), (k,w,hex(U),len(hits))
            return 'valid'
        assert 0<=l<maximum
        return l

def prepare():
    witnesses()
    short_results={}
    families={}
    outer={p['gap']:p for p in map(json.loads,Path('pinned/outer.jsonl').read_text().splitlines())}
    for y,choices in enumerate_small((1,2),True):
        for idx,(B,w,s,U,V) in enumerate(choices):
            tag=f'f{y}_{B}_{s}_{idx}'
            families[tag]=(w,U,V,0,0,0,0)
            offsets={}
            for k in range(5,22):
                u,v=grow(U,w,k-5),grow(V,w,k-5)
                assert (u|v)==agreement(k*w+s+1-y,B)
                l=short(k,w,u,v,4*w)
                if l is not None: offsets[k]=l
            short_results[tag]=offsets
    for y in range(1,26,2):
        tag=f't{y}'
        offsets={}
        w=4*y
        for k in range(1,22):
            m=k*w+1
            S=agreement(m,(1<<y)-1)
            U,=colors(S)
            assert U==claim_formula(m,y)
            V=S^U
            if k==5:
                targets=(outer[y]['even'][:2]+outer[y]['odd'][:2]) if y>1 else (0,0,0,0)
                families[tag]=(w,U,V,*targets)
            elif k>5:
                _,a,b,*_=families[tag]
                assert (grow(a,w,k-5),grow(b,w,k-5))==(U,V)
            l=short(k,w,U,V,(2*w if y>1 else m+1),y==1)
            if l is not None: offsets[k]=l
        if y==1:
            assert [k for k,l in offsets.items() if l=='valid']==[1,3]
            print('extra gap-one odd finite checks',offsets,flush=True)
            del families[tag]
            continue
        short_results[tag]=offsets
        if y>1: assert len(offsets)==outer[y]['short_pass']
        print('two runs',y,'short affine cases',offsets,flush=True)
    def encode(U,V):
        return ''.join('A' if (U>>i)&1 else 'B' if (V>>i)&1 else '.' for i in range((U|V).bit_length()))
    with open('cover.dat','w') as file:
        for name in sorted(families, key=lambda name: (name[0]=='f',len(name),name)):
            w,U,V,*targets=families[name]
            print(name,w,encode(U,V),*targets,file=file)
    Path('short.json').write_text(json.dumps(short_results,indent=1)+'\n')

def read_results():
    short_results=json.loads(Path('short.json').read_text())
    long={}
    for s in Path('cover.out').read_text().splitlines():
        tag,r,a,p,n,*checks=s.split()
        r,a,p,n=map(int,(r,a,p,n))
        assert r in (22,23) and a>=r and p%2==0 and (a-r)%2==0
        offsets={int(k):int(l) for k,l in (x.split('/') for x in checks)}
        assert len(offsets)==n and r not in long.setdefault(tag,{})
        long[tag][r]=(a,p,offsets)
    assert set(long)==set(short_results)
    return short_results,long

def compare():
    short_results,long=read_results()
    outer={p['gap']:p for p in map(json.loads,Path('pinned/outer.jsonl').read_text().splitlines())}
    small={p['gap']:p for p in map(json.loads,Path('pinned/small.jsonl').read_text().splitlines())}
    stats=defaultdict(list)
    periods=defaultdict(list)
    total=Counter()
    for tag in short_results:
        first=list(short_results[tag].values())
        data=long[tag]
        assert set(data)=={22,23}
        recs=[data[r] for r in (22,23)]
        both=[l for a,p,checks in recs for l in checks.values()]
        if tag[0]=='t':
            y=int(tag[1:])
            pkt=outer[y]
            assert max(first+both)==pkt['last']
            for name,(a,p,checks) in zip(('even','odd'),recs):
                start,period,n=pkt[name]
                assert start>=a and period%p==0 and len(checks)==n
                total['outer_representatives']+=(start+period-(22 if name=='even' else 23))//2
                total['outer_inner']+=len(checks)
            total['outer_short']+=len(first)
            print('outer',y,'f',len(first),'even',recs[0][:2],'odd',recs[1][:2],
                  'a',len(both),'last',max(first+both))
        else:
            y,B,s,_=map(int,tag[1:].split('_'))
            stats[y]+=first+both
            total['family_inner']+=len(both)
            total['family_short']+=len(first)
            periods[y].append((B,s,*[((a-r)//2,p//2) for r,(a,p,_) in zip((22,23),recs)]))
            total['family_representatives']+=sum((a+p-r)//2 for r,(a,p,_) in zip((22,23),recs))
    for y in range(2,6):
        pkt=small[y]
        expected=sorted((row[0],row[1],tuple(row[3]),tuple(row[4])) for row in pkt['checks'] if row[2]=='transfer')
        actual=sorted(periods[y])
        print('family',y,'I',len(stats[y]),'last',max(stats[y]),'canonical vs packed periods equal',actual==expected)
        assert max(stats[y])==pkt['last']
        print('delta passes canonical minus packed',len(stats[y])-pkt['exact'])
    print('totals',dict(total))
    print('See reconcile.py for replay in the manuscript tuple windows.')

if __name__=='__main__':
    if sys.argv[1]=='prepare': prepare()
    elif sys.argv[1]=='compare': compare()
    else: raise ValueError(sys.argv)
