"""One order-four multiplier at length 111, other word unrestricted.

The two words at 37 have already been certified in four.py. The finite
ledger records each independent search interval, including both types
of action and the exact serialized outputs of the three generators by
digest. The two sets of short vectors can be tested without lattice
reduction. The complete projection and arithmetic search is --quartic.
"""
from collections import Counter, defaultdict
from functools import cache,lru_cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
from lift import check
from four import corr,entries,expand

if not __debug__:
    raise SystemExit('Disable Python optimization.')

E=Path(__file__).resolve().parents[1]/'evidence'
BOOK='756c97ccb1f235561b6c8a836e4bdc9d6d8d82f3c316b8c4f58844a4d56a38e1'
CL={pow(2,i,37):i%12 for i in range(36)}
I=[pow(2,j,37)for j in range(12)]
WORDS=json.loads((E/'four-partners.json').read_text())
KEYS=sorted(WORDS)
COLS=defaultdict(list)
for t in product((-3,-1,1,3),repeat=3):
    COLS[sum(t)].append(t)


def sha(data):
    return sha256(data).hexdigest()


def read():
    b=(E/'quartic.json').read_bytes()
    assert sha(b)==BOOK
    return json.loads(b)


def triples(flip):
    # Enumerate the small total table independently.
    r=range(-21,22,2)
    a=[(u,v,1-u-v)for u in r for v in r if u<=v<=1-u-v<=21]
    sq=lambda x:sum(j*j for j in x)
    b=[s for s in a if any(sq(s)+sq(t)==446 for t in a)]
    if not flip:
        assert len(b)==17
        return b
    c=[(1-2*j,j,j)for j in r if tuple(sorted((1-2*j,j,j))) in b]
    assert len(c)==4
    return c


@cache
def weights(key):
    cases={0}
    for t in WORDS[key]:
        nj={sum(abs(i)==3 for i in h) for h in COLS[t]}
        cases={a+b for a in cases for b in nj if a+b<=55}
    return sum(1<<k for k in cases)


def jobs():
    for j,k in enumerate(KEYS):
        x=entries(k)
        check(expand(x),WORDS[k])
        for g in (0,1):
            for s in triples(g):
                for c in COLS[x[0]]:
                    if g:
                        if c[1]!=c[2] or (s[1]-c[1])%4:continue
                    if any((s[t]-c[t])%8!=4 for t in range(1 if g else 3)):continue
                    yield (j,g,*s,*c,weights(k),*x)


def input_bytes(a):
    return (E/'cosines.txt').read_bytes().rstrip()+b'\n'+(' '.join(map(str,a))+'\n').encode()


@lru_cache(maxsize=300)
def volume(x,flip,tie):
    if not x:return {(0,0,0):1}
    d=Counter()
    for v in COLS[x[-1]]:
        if tie and v[1]!=v[2]:continue
        u=0 if flip else v[1]
        r=sum(abs(j)==3 for j in v)
        for (i,j,t),n in volume(x[:-1],flip,tie).items():
            if t+r<=13:d[i+v[0],j+u,t+r]+=n
    return d


def predict(a):
    j,g,p,q,r,b,c,d,mask,h,*x=a
    z=sum(abs(v)==3 for v in (b,c,d))
    def count(tie):
        m=volume(tuple(sorted(x)),g,tie)
        return sum(n for (s,t,k),n in m.items()
                   if 4*s+b==p and (g or 4*t+c==q)
                   and 55>=z+4*k and mask>>(55-z-4*k)&1)
    n=count(False)
    m=count(True)if g else n
    assert (n+m)%2==0
    return [n,(n+m)//2]


# Strong probable prime tests to the first twelve prime bases. The
# Sorenson--Webster bound is 318665857834031151167461 > 2^73.
@lru_cache(maxsize=24000)
def prime(p):
    assert isinstance(p,int)and 1<p<2**73
    if p<=37:
        assert all(p%i for i in range(2,p))
        return
    assert p%2
    r=p-1
    while r%2==0:r//=2
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,r,p)
        y=r
        if x==1:continue
        while x!=p-1 and y<p-1:
            y*=2
            x=x*x%p
        assert x==p-1 and y<p-1


@lru_cache(maxsize=24000)
def root(p):
    prime(p)
    assert p%37==1
    for j in range(2,p):
        u=pow(j,(p-1)//37,p)
        if u!=1:
            assert u and pow(u,37,p)==1
            return u
    raise ValueError('primitive root')


def lift_root(p,k):
    # Newton iteration, independent of the p-power lift.
    u=root(p)
    a=p
    while a<p**k:
        a*=p
        u=(u-(pow(u,37,a)-1)*pow(37*pow(u,36,a),-1,a))%a
    assert u%p==root(p)and pow(u,37,a)==1
    return u


# Integer packing gives ordinary cyclic convolution mod 3, followed by
# elimination of Z^36. Each coefficient before reduction is at most 144.
def residue(v):
    assert len(v)==37
    return int.from_bytes(bytes((t-v[-1])%3 for t in v[:-1]),'little')


def mul(a,b):
    t=(a*b).to_bytes(74,'little')
    return residue([t[j]+t[j+37]for j in range(37)])


def sigma(v,h):
    u=[0]*37
    for k,x in enumerate(v):
        u[k*h%37]=x
    return residue(u)


def auto(a,h):
    return sigma(a.to_bytes(37,'little'),h)


def triple(a):
    return mul(a,mul(auto(a,10),auto(a,26)))


def unit(a):
    # Both factors of Phi_37 modulo three have degree 18.
    x,y,k=a,1,3**18-1
    while k:
        if k&1:y=mul(x,y)
        x=mul(x,x);k//=2
    return y==1


def goals(y):
    a,b=residue(y),sigma(y,-1)
    assert unit(a)and unit(b)
    u=mul(auto(a,10),b)
    v=mul(auto(b,10),a)
    # The quotient cannot be a root of unity.
    for i in range(37):
        z=mul(v,residue([int(k==i)for k in range(37)]))
        assert u!=z and u!=mul(2,z)
    return triple(a),triple(b)


def generator(p,v):
    # J has integer coefficients constant on 2^i H3 and constant term 0.
    assert len(v)==12 and all(type(j)is int for j in v)
    x=[0]+[v[CL[i]]for i in range(1,37)]
    n=sum(j*j for j in x)
    assert all(sum(a*b for a,b in zip(x,x[i:]+x[:i]))==n-p for i in I[:6])
    g=root(p)
    u=[1]
    for _ in range(36):
        u.append(u[-1]*g%p)
    assert all(sum(t*u[i*j%37]for j,t in enumerate(x))%p==0 for i in I[:6])
    # sigma_32(J)/sigma_64(J). Invert by complex conjugation and division by p.
    a=mul(sigma(x,32),sigma(x,-64))
    return a if p%3==1 else mul(2,a)


@lru_cache(maxsize=20000)
def term(a,h,t):
    u=auto(a,pow(h,-1,37)*(1 if t>0 else -1))
    v=1
    for _ in range(abs(t)):v=mul(v,u)
    return v


@lru_cache(maxsize=100000)
def product3(a,b):
    return mul(a,b)


def matches(table,opt,goal):
    a,b=goal
    for p,h,t in opt:
        b=product3(b,term(table[p],h,t))
    return a==b


def check_vector(y,row,flag,v):
    # Verify V V* and every denominator place after clearing D.
    loc=defaultdict(Counter)
    assert row and flag in (0,1) and len(v)==37 and not sum(v)
    for p,h,u in row:
        assert 0<h<37 and 0<abs(u)<=10
        loc[p][h]+=u
        loc[p][-h%37]-=u
        if flag:
            # divisor of Delta/sigma_10 Delta
            loc[p][26*h%37]-=u
            loc[p][-26*h%37]+=u
    den=1
    for p,ex in loc.items():
        k=max(ex.values())
        if not k:continue
        den*=p**k
        g=lift_root(p,2*k)
        mod=p**(2*k)
        power=[pow(g,i,mod)for i in range(37)]
        for j in range(1,37):
            e=k+ex[j]
            assert 0<=e<=2*k
            assert sum(t*power[i*j%37]for i,t in enumerate(v))%p**e==0
    n=den*den
    q=corr(v)
    d=q.index(-n)
    assert q==[n*(2*(i==0)-(i==d)-(i==37-d))for i in range(37)]
    # Reduction at 1 fixes the sign. A different choice of d is absorbed
    # by changing sign and translating.
    u=sum(i*t for i,t in enumerate(v))
    s=1 if (u+d*den)%37==0 else -1
    assert (s*u+d*den)%37==0
    a,b=residue(y),sigma(y,-1)
    if flag:
        a,b=mul(a,sigma(y,-10)),mul(b,sigma(y,10))
    lhs=(mul(a,residue([den*((i==0)-(i==d))for i in range(37)])))
    rhs=mul(b,residue([s*x for x in v]))
    return [i for i in range(37)if mul(rhs,residue([int(k==i)for k in range(37)]))==lhs]


def certificates(book):
    jraw=(E/'quartic-periods.txt').read_bytes()
    assert sha(jraw)==book['periods']
    table={}
    for l in jraw.splitlines():
        p,*v=map(int,l.split())
        assert p not in table
        table[p]=generator(p,v)
    return table


def summary(book,table):
    data=book['jobs']
    assert set(jobs())=={tuple(s['case'])for s in data} and len(data)==len(set(jobs()))==85
    n=Counter()
    for rec in data:
        a=rec['case']
        assert rec['input']==sha(input_bytes(a))
        assert rec['search'][:2]==predict(a)
        b,c,d=rec['search']
        x,y,z,u,v=rec['norm']
        i,j,k=rec['kappa']
        assert b>=c>=d==x>=y>=z>=u>=v==i>=j and k>=j
        assert all(len(t)==64 and int(t,16)>=0 for t in rec['hashes'])
        assert len(rec['hashes'])==3 and len(rec['last'])<=k
        n.update(raw=b,oriented=c,spectral=d,positive=y,local=z,split=u,
                 after_single=v,after_symbol=j,assignments=k,final=len(rec['last']))
    assert n['raw']==1996648685 and n['oriented']==1287619470 and n['spectral']==14267267
    print('order four, length 111',dict(n),'periods',len(table),flush=True)
    return n


def verify():
    book=read()
    for y in WORDS.values():goals(y)
    table=certificates(book)
    from quartic_last import check_case
    stats=summary(book,table)
    assert [stats[k]for k in ('positive','local','split','after_single','after_symbol',
                               'assignments','final')]==[14260437,11031907,5073650,
                                                       1102149,350375,2189172,6845]
    assert len(table)==197848
    deferred=total=0
    for rec in book['jobs']:
        y=WORDS[KEYS[rec['case'][0]]]
        aim=goals(y)
        for j,opt,flag,v in rec['last']:
            assert 0<=j<rec['search'][-1]
            assert flag or matches(table,opt,aim)
            deferred+=flag
            hits=check_vector(y,opt,flag,v)
            if hits:
                check_case(rec['case'],j,opt,flag,v,hits)
                total+=len(hits)
    assert total==1 and deferred==36
    print('All saved order-four short vectors checked.')


def classify(norms,candidates,y,table):
    # Re-evaluate the mod 3 condition by direct cyclic multiplication.
    def fixed(p):
        return p==37 or pow(p,9,37)!=1 or p%37==1
    a={int(s.split()[0]):all(fixed(int(p))for p in s.split()[3:-10])for s in norms}
    goal=goals(y)
    for raw in candidates:
        w=iter(map(int,raw.split()))
        t,k=next(w),next(w)
        for _ in range(k):
            opt=[[next(w),next(w),next(w)]for __ in range(next(w))]
            if not a[t] or matches(table,opt,goal):
                yield [t,opt,int(not a[t])]
        assert not list(w)


def replay(cache):
    book=read()
    table=certificates(book)
    for j,rec in enumerate(book['jobs']):
        a=rec['case']
        f=cache.folder/f'quartic-input-{j}'
        f.write_bytes(input_bytes(a))
        source=f
        for exe,labels,tag,dig in zip(('quartic','quartic_norm','quartic_kappa'),
                                    (['done',*a[:2]],['norm'],['kappa']),
                                    ('search','norm','kappa'),rec['hashes']):
            err=(' '.join(map(str,labels+rec[tag]))+'\n').encode()
            path=cache.job(exe+'-'+str(j),[cache.compile(exe)],stdin=f,err=err)
            assert sha(path.read_bytes())==dig
            if tag=='search':basis=path
            if tag=='norm':norms=path
            f=path
        ns=cache.job('quartic-norms-'+str(j),[cache.compile('quartic_norm'),'norm-only'],
                     stdin=basis,err=b'norm 0 0 0 0 0\n')
        checkrow=('checked '+' '.join(map(str,rec['search']))+'\n').encode()
        cache.job('quartic-join-'+str(j),[cache.compile('check_quartic'),basis,ns],
                  stdin=source,sources=[basis,ns],out=checkrow)
        desired=('audit '+' '.join(map(str,rec['norm']+rec['kappa'][1:]))+'\n').encode()
        cache.job('quartic-arith-'+str(j),[cache.compile('check_quartic_arith'),basis,ns,norms,f],
                  sources=[basis,ns,norms,f],out=desired)
        from quartic_last import SHAPE,INDEX,TRIPLES,VALUES
        if tuple(a[:8])==SHAPE:
            from itertools import islice
            with basis.open()as src:
                line=next(islice(src,INDEX,None))
                assert line.split()==[*map(str,VALUES),TRIPLES]
        with norms.open('rb')as nf,f.open('rb')as cf:
            rows=classify(nf,cf,WORDS[KEYS[a[0]]],table)
            assert list(rows)==[r[:3]for r in rec['last']]


if __name__=='__main__':verify()
