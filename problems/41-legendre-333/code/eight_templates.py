"""Enumerate ternary residues and their allowed promotions for weight eight."""
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations_with_replacement,product
from math import comb
from pathlib import Path
from hashlib import sha256

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

E=Path(__file__).resolve().parents[1]/"evidence"
INDEX="c2f6077b6f10cf77fa627d2a419458b255dfc0ef1fba95c4c2d57139374da47c"


def presets():
    a=[]
    data=(E/"eight-templates.txt").read_bytes()
    assert sha256(data).hexdigest()==INDEX
    for raw in data.decode().splitlines():
        k,g,v,w=raw.split()
        assert int(k)==len(a) and len(v)==len(w)==37 and set(v+w)<={"0","1","2"}
        assert int(g)>=28 and v[:int(g)]==w[:int(g)]=="1"*int(g)
        a.append(tuple(tuple(int(r)-1 for r in s)for s in (v,w)))
    return a


def adjust(x,cost):
    if cost==0:return [x]
    res=[]
    S=[i for i,v in enumerate(x)if v]
    for p in combinations_with_replacement(S,cost):
        q=list(x)
        for j in p:q[j]=x[j]*(7 if p[0]==p[-1]and cost==2 else -5)
        res.append(tuple(q))
    return res


def occ(x):
    n=x.count(0)
    s=(1-sum(x)+3*n)
    assert s%6==0
    return comb(n,s//6)


@cache
def dec(x,d):
    pos=[(j,r)for j,r in enumerate(x)if r]
    return min(tuple(sorted(((j-b)*d*e%37,r)for j,r in pos))for b,s in pos for e in (1,-1))


def pair_key(x,y):
    return min(tuple(sorted((dec(x,d),dec(y,d))))for d in range(1,19))


def chambers():
    rows=presets()
    done=set()
    for k,(v,w) in enumerate(rows):
        for i in range(3):
            pairs={}
            for x,y in product(adjust(v,i),adjust(w,2-i)):
                key=pair_key(x,y)
                if key in done:continue
                value=(x,y)
                if key not in pairs or value<pairs[key]:pairs[key]=value
            if not pairs:continue
            a=sorted({x for x,y in pairs.values()})
            b=sorted({y for x,y in pairs.values()})
            done.update(pairs)
            if i==2 or i==1 and sum(map(occ,a))>sum(map(occ,b)):a,b=b,a
            yield k,i,a,b,len(pairs)


def primary():
    M=defaultdict(list)
    for k,i,a,b,n in chambers():
        key=tuple(a)
        M[key].append((k,i,b,n))
    for key,items in M.items():
        name='-'.join(f'{k:02d}{i}'for k,i,b,n in items)
        a=list(key)
        b=sorted({u for k,i,z,n in items for u in z})
        n=sum(n for k,i,z,n in items)
        yield name,a,b,n


def groups():
    def graph():
        bag=list(primary())
        while bag:
            name,a,b,n=bag.pop(0)
            a=set(a);b=set(b)
            for m,(s,r,t,j) in list(enumerate(bag))[::-1]:
                r=set(r);t=set(t)
                if (r|t).isdisjoint(a|b):continue
                if a&t or b&r:r,t=t,r
                assert not(a&t or b&r)
                bag.pop(m);a|=r;b|=t;name+='-'+s;n+=j
            assert not a&b
            # For this merged comparison of the single fives,
            # keep the three repeated templates in memory.
            if name=='061-071':a,b=b,a
            yield name,sorted(a),sorted(b),n
    a=list(graph())
    words=[w for _,x,y,_ in a for w in x+y]
    assert len(words)==len(set(words))==643 and sum(n for _,x,y,n in a)==769
    assert sum(map(occ,words))==693926529870
    yield from a


@cache
def normal(v):
    m=sum(v)
    assert m%3==1 and 0<abs(m)<37
    c=sum(j*r for j,r in enumerate(v))*pow(m,-1,37)%37
    jv=[(j-c,r) for j,r in enumerate(v)if r]
    def alt(k):return tuple(sorted((j*k%37,r)for j,r in jv))
    return tuple(min(alt(k),alt(-k))for k in range(1,19))


def key(x,y):
    return min(tuple(sorted(p))for p in zip(normal(x),normal(y),strict=True))


def allp(x,y):
    terms=[(k,j,s)for k,v in enumerate((x,y))for j,s in enumerate(v)if s]
    assert len(terms)==8
    for i,(k,j,s) in enumerate(terms):
        for h in range(i+1):
            m,t,r=terms[h]
            a=[list(x),list(y)]
            if h==i:a[k][j]=7*s
            else:
                a[k][j]=-5*s
                a[m][t]=-5*r
            yield tuple(a[0]),tuple(a[1])


def corr(x,y):
    assert len(x)==len(y)==37 and sum(x)%3==sum(y)%3==1
    m,n=37-x.count(0),37-y.count(0)
    assert m+n==8 and 1<=m<=n
    for d in range(19):
        assert (sum(v[j]*v[j-d] for v in (x,y)for j in range(37))-2*(d==0))%3==0
    return m


def centered(w):
    c=sum(j*r for j,r in enumerate(w))*pow(sum(w),-1,37)%37
    return w[c:]+w[:c]


def center_orbit(x,y):
    a,b=centered(x),centered(y)
    def move(v,d):
        return tuple(v[i*d%37]for i in range(37))
    orbit=set()
    for d in range(1,37):
        for e in (-1,1):
            p,q=move(a,d),move(b,d*e)
            orbit.add((p,q))
            if p.count(0)==q.count(0):orbit.add((q,p))
    return orbit


def parse(data):
    x,y=data.split()
    assert set(x+y)<={'0','1','2'}
    a,b=(tuple(int(t)-1 for t in s)for s in (x,y))
    corr(a,b)
    return a,b


def compare_lists(state,full):
    marks=b"1 1 1 0\n1 7 11965008 0\n2 2 18 0\n2 6 1319472 36\n3 3 630 0\n3 5 129591 576\n4 4 8925 0\n4 4 8925 1728\n"
    prog='eight_centers'
    res=state.job(prog,[state.compile(prog)],err=marks)
    a=list(map(parse,res.read_text().splitlines()))
    assert len(a)==len(full) and set(a)==full
    marks=b"2 1 7916832 1 12\n3 105 647955 52 480\n4 2975 35700 1371 2304\n"
    prog='eight_anchors'
    res=state.job(prog,[state.compile(prog)],err=marks)
    b=list(map(parse,res.read_text().splitlines()))
    assert len(b)==len(set(b))==2796
    assert all(x[0] and x[1] and y[0] for x,y in b)
    assert Counter(37-x.count(0) for x,y in b)=={2:12,3:480,4:2304}
    assert {pair_key(x,y)for x,y in b}=={pair_key(x,y)for x,y in presets()}


def verify(state=None):
    full=set()
    seen_res=set()
    allwords=set()
    w=Counter()
    for x,y in presets():
        m=corr(x,y)
        assert key(x,y)not in seen_res
        seen_res.add(key(x,y))
        full.update(center_orbit(x,y))
        for u,v in allp(x,y):
            label=key(u,v)
            if label not in allwords:
                top=max(map(abs,u+v))
                w[m,top]+=1
                allwords.add(label)
    assert len(full)==2340 and len(seen_res)==23
    assert Counter(37-x.count(0)for x,y in full)=={2:36,3:576,4:1728}
    assert Counter(37-x.count(0)for x,y in presets())=={2:1,3:9,4:13}
    assert w=={(2,5):22,(2,7):7,(3,5):232,(3,7):68,(4,5):342,(4,7):98}
    for l,t in enumerate([1,18,630,8925,129591,1319472,11965008],1):
        assert comb(37,l)*sum(comb(l,i)for i in range(l+1)if (l-2*i)%3==1)==37*t
    if state is not None:compare_lists(state,full)
    links=n=left=right=0
    seen=set();members=set()
    tests=list(groups())
    assert len(tests)==len({name for name,*_ in tests})==62
    for name,a,b,d in tests:
        links+=len(a)*len(b)
        left+=sum(map(occ,a));right+=sum(map(occ,b))
        assert a and b
        new={key(u,v)for u in a for v in b}
        assert new<=allwords and len(new-seen)==d
        seen.update(new)
        for word in a+b:
            assert word not in members and word[:28]==(0,)*28
            members.add(word)
            zeros=sum(1 for c in word if not c)
            ns=[j for j in range(zeros+1)if 3*(2*j-zeros)+sum(word)==1]
            assert len(ns)==1 and comb(zeros,ns[0])==occ(word)
            n+=occ(word)
    assert links==775 and seen==allwords and len(seen)==769 and len(members)==643
    assert sum(len(a) for name,a,b,d in tests)==131
    assert (left,right)==(137323297335,556603232535)
    assert n==left+right
    print("Eight residues",len(full),"centered pairs,",len(seen_res),"classes,",len(seen),"templates up to equivalence,",n,"individual rows",flush=True)

if __name__=='__main__':verify()
