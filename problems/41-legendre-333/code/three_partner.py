"""One-sided H3 at length 37. Check completeness by counting ideals.

Each entry gives T in minimal orbit order, the prime factors of its
norm (with repetition), x in least rotations, and all the alternative
centered odd y in the orientation of T, modulo H6. Keeping even the
out-of-alphabet solutions makes the upper bound check exact.
"""
from collections import Counter
from functools import cache
from hashlib import sha256
from math import gcd,prod
from pathlib import Path
import json
from four import corr,determinant,entries
from four_swaps import symbol
from quartic import prime,root,lift_root
if not __debug__:
    raise SystemExit('Disable Python optimization.')

E=Path(__file__).resolve().parents[1]/'evidence'
BOOK='9d4a1ee72fde3fe97dc9aea0e54914f609c0b3373965096a76fee9e4d7341667'
CL={pow(2,i,37):i%12 for i in range(36)}
CL[0]=12
C=[[j for j in range(1,37)if CL[j]%6==i]for i in range(6)]
UNITS=C[0]


def expand(w):
    return [w[0]]+[w[1+CL[i]%6]for i in range(1,37)]


def signature(x):
    assert len(x)==13 and all('0'<=t<='9'for t in x)
    assert all(x[:12]<(x[:12]*2)[i:i+12]for i in range(1,12))
    a=entries(x)
    v=[a[CL[i]]for i in range(37)]
    assert sum(v)==1
    u=corr(v)
    t=[(668*(j==0)-55-u[j])//4 for j in range(37)]
    k=[t[1<<i]for i in range(6)]
    assert t==expand([t[0],*k])
    r=min(range(6),key=lambda j:k[j:]+k[:j])
    assert (u[0]-37)%24==0 and 37<=u[0]<=613
    return [t[0],*k[r:],*k[:r]],(u[0]-37)//24,r


def norm(t):
    # Matrix of multiplication in the period basis of degree six.
    return determinant([[sum(t[(i-j)%37]-t[-j]for j in orb)for orb in C]
                        for i in (1,2,4,8,16,32)])


def trim(f):
    while f and not f[-1]:f.pop()
    return f


def rem(f,g,p):
    assert g[-1]==1
    a=list(f)
    while len(a)>=len(g):
        x=a.pop()%p
        if x:
            n=len(a)-len(g)+1
            for i,b in enumerate(g[:-1]):a[n+i]-=x*b
    return trim([x%p for x in a])


def gcdpoly(f,g,p):
    while g:
        w=pow(g[-1],-1,p)
        g=[x*w%p for x in g]
        f,g=g,rem(f,g,p)
    assert f[-1]==1
    return f


def lifted(g,p,e):
    # Lift a monic divisor of X^37-1. The inverse of the cofactor
    # modulo g is X g'(X)/37 in characteristic p.
    phi=[-1]+[0]*36+[1]
    inv=[i*a*pow(37,-1,p)%p for i,a in enumerate(g)]
    h=g[:]
    for k in range(1,e):
        q=p**k
        w=rem(phi,h,q*p)
        assert all(a%q==0 for a in w)
        u=[0]*(len(w)+len(g))
        for i,c in enumerate(w):
            for j,a in enumerate(inv):u[i+j]+=(c//q)*a
        for i,c in enumerate(rem(u,g,p)):h[i]+=q*c
    assert not rem(phi,h,p**e)
    return h


def multiplicities(t,p,a,f):
    # Count primes in the sextic field by valuation, using successively
    # lifted gcds. No splitting algorithm is required.
    g=[1]*37
    left=a//f
    counts=[]
    for j in range(1,left+1):
        w=rem(t,lifted(g,p,j),p**j)
        assert all(x%p**(j-1)==0 for x in w)
        g=gcdpoly(g,[x//p**(j-1)for x in w],p)
        assert (len(g)-1)%(6*f)==0
        n=(len(g)-1)//(6*f)
        assert 0<n<=left
        counts.append(n)
        left-=n
        if not left:break
        if n==1:
            counts.extend([1]*left)
            left=0
            break
    assert not left
    counts.append(0)
    return [j for j in range(1,len(counts))for _ in range(counts[j-1]-counts[j])]


@cache
def kappa(p):
    return symbol(p,root(p))


def bound(t,ps):
    assert norm(t)==prod(ps)>0 and sorted(ps)==ps
    ways=[1]+[0]*36
    fixed=other=1
    for p,a in Counter(ps).items():
        prime(p)
        d=next(j for j in range(1,37)if pow(p,j,37)==1)
        f=d//gcd(6,d)
        assert a%f==0
        if d!=1:
            exps=multiplicities(t,p,a,f)
            assert sum(exps)*f==a
            if d%2==0:
                assert a%(2*f)==0
                if any(e%2 for e in exps):other=0
            else:
                assert d in (3,9)
                other*=prod(e+1 for e in exps)
            continue
        g=lift_root(p,a)
        m=p**a
        total=0
        for h in (1,2,4,8,16,32):
            s=sum(w*pow(g,h*i,m)for i,w in enumerate(t))
            e=sum(s%p**j==0 for j in range(1,a+1))
            if not e:continue
            total+=e
            fixed*=e+1
            for r in (1,10,26):
                val=kappa(p)*pow(h*r,31,37)%37
                ways=[sum(ways[(j-v*val)%37]for v in range(e+1))for j in range(37)]
        assert total==a
    n=ways[0]-fixed
    assert n>0 and n%6==0
    return n//6*other


def normalize(k,ps,xs,ys):
    assert len(k)==7 and k[1:]==min(k[i:]+k[1:i]for i in range(1,7))
    assert len({tuple(k[i:]+k[1:i])for i in range(1,7)})==6
    assert xs and sorted(set(xs))==xs
    t=expand(k)
    assert len(ys)==bound(t,ps)
    assert sorted(set(map(tuple,ys)))==list(map(tuple,ys))
    accepted=[]
    for y in ys:
        assert len(y)==37 and all(type(a)is int and a%2 for a in y)
        assert sum(y)==1 and sum(i*a for i,a in enumerate(y))%37==0
        assert corr(y)==[37+4*b for b in t]
        assert all(y<[y[i*r%37]for i in range(37)]for r in UNITS if r!=1)
        if max(map(abs,y))<=9:accepted.append(y)
    return accepted


@cache
def count(r,s,n):
    if not r:return int(s==0 and n==0)
    if s*s>n*r or n<r or (n-r)%8:return 0
    return sum(count(r-1,s-a,n-a*a)for a in range(-9,10,2))


def volume(i):
    def fixed(d):
        m=12//d
        z=0
        for h in (-5,1,7):
            n=37+24*i-h*h
            if (1-h)%(3*m)==0 and n%(3*m)==0:z+=count(d,(1-h)//(3*m),n//(3*m))
        return z
    t=sum(fixed(gcd(a,12))for a in range(12))
    assert t%12==0
    return [t//12,fixed(12)]


def affine3(y):
    return [c for c in range(37)
            if all((y[(10*i+c)%37]-a)%3==0 for i,a in enumerate(y))]


def exceptions(book):
    for k,ps,xs,ys in book['data']:
        for y in ys:
            if max(map(abs,y))>9:continue
            v=affine3(y)
            if not v:continue
            assert len(v)==1 and v[0]!=0
            h=pow(-9,-1,37)*v[0]%37
            b=y[h:]+y[:h]
            assert all((b[i]-b[(10*i)%37])%3==0 for i in range(37))
            for x in xs:
                r=signature(x)[-1]
                a=entries(x)
                w=[a[-1]]+[a[(CL[i]+r)%12]for i in range(1,37)]
                assert all(t+u==668*(j==0)-18 for j,(t,u)in enumerate(zip(corr(w),corr(b))))
                yield x,r,h,''.join(str((u+9)//2)for u in b)


def ledger(book,statistics=True):
    bins=[[]for _ in range(25)]
    seen=set()
    results=Counter()
    for k,ps,xs,ys in book['data']:
        words=normalize(k,ps,xs,ys)if statistics else []
        results['targets']+=1
        results['zero']+=not ys
        results['witnesses']+=len(ys)
        results['bounded']+=len(words)
        for x in xs:
            u,i,r=signature(x)
            assert x not in seen and u==k
            seen.add(x)
            bins[i].append(' '.join(map(str,[x,prod(ps),*ps])))
            results['inputs']+=1
            results['viable']+=bool(words)
            results['classes']+=len(words)
    out=[]
    assert len(book['levels'])==25
    for i,(v,b)in enumerate(zip(book['levels'],bins)):
        assert v[:2]==volume(i)and len(v)==8 and v[-1]==len(b)
        assert all(x>=y for x,y in zip([v[0],*v[2:]],v[2:]))
        out.append(sorted(b)+['done '+' '.join(map(str,[37+24*i,*v]))])
    if statistics:
        total=list(map(sum,zip(*book['levels'])))
        assert total==[295627779,3547525280,6664614,6648690,2426437,999065,135717,40608]
        assert results==dict(targets=22827,zero=6859,witnesses=34955,bounded=33892,
                             inputs=40608,viable=28202,classes=60439)
        pairs=sorted(exceptions(book))
        assert len(pairs)==10 and len({x for x,r,h,b in pairs})==5
        print('one H3 margin',total,dict(results),flush=True)
        print('affine exceptions mod 3',len(pairs))
    return out


def read():
    b=(E/'three-partner.json').read_bytes()
    assert sha256(b).hexdigest()==BOOK
    return json.loads(b)


def verify():
    ledger(read())


def replay(cache):
    rows=ledger(read(),False)
    for i,data in enumerate(rows):
        for code in ('three_partner','check_three_partner'):
            f=cache.job(code+'-'+str(i),[cache.compile(code),i],stdin=E/'cosines.txt')
            s=f.read_text().splitlines()
            assert sorted(s[:-1])+s[-1:]==data


if __name__=='__main__':verify()
