"""An extra order-three symmetry on the powers of two even 111-words."""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product
from math import comb, gcd, prod
import json
from pathlib import Path
import reflection as r
import quadratic
from quartic import prime
from three_partner import norm,CL
from mixed import order

if not __debug__:
    raise SystemExit("Disable Python optimization.")

E=Path(__file__).resolve().parents[1]/'evidence'
CASES=(4,16,19,28,43,64,67,76)
TAIL=((-5,-3,9,43),(-13,5,9,67),(-13,7,7,28))
BOOK='1ad7e9ca952834fb2d49bab90eea32fb842173a426a978ceb3a65d2b53036eef'


def read():
    data=(E/'even-powers.json').read_bytes()
    assert sha256(data).hexdigest()==BOOK
    return json.loads(data)


def eligible(p):
    return p!=37 and r.unpinned(p)


def records(rows):
    for s in rows[:-1]:
        h,m,*v=map(int,s.split())
        t=v[:6]+[1+3*m]
        n,k,*rest=v[6:]
        ps=rest[:k]
        z,l,*qs=rest[k:]
        assert l==len(qs) and n>0 and z>0
        yield h,t,n,ps,z,qs


def check_choices(t,ps,symbols):
    # At a repeated rational prime of order four take no restriction
    # on this side. This is an enlargement.
    if any(order(p)==4 and k>2 for p,k in Counter(ps).items()):return True
    ways={(0,0):1}
    fixed=1
    for p,k in Counter(ps).items():
        if not eligible(p):continue
        v=symbols[p]
        a,b=v[-1] if order(p)==4 else v[-2:]
        u=p*p if order(p)==4 else p
        deg=next(j for j in range(1,19)if pow(u,j,19)==1)
        for h,e in r.places(p,k,t,v):
            fixed*=1+e
            for j in (h,h+6,h+12):
                m=pow(deg,-1,19)
                add=a*pow(15,j,19)*m%19
                sub=b*pow(17,j,19)*m%19
                old=ways
                ways=Counter()
                for (x,y),w in old.items():
                    for q in range(-e,e+1,2):
                        ways[(x+add*q)%19,(y+sub*q)%19]+=w
    assert fixed>1 and ways[0,0]>=fixed
    independent=ways[0,0]>fixed
    # The other test groups full triples of valuations by both symbols.
    assert independent==bool(next(r.tests(t,ps,symbols),None))
    return independent


@cache
def volume(m,s,b):
    if b<0 or s*s>b*m:return 0
    if not m:return int(s==0)
    return sum(volume(m-1,s-u,b-u*u)for u in range(-11,12))


def counts(p):
    ordered=rotated=0
    for m in range(56):
        t=1+3*m
        if (p-t)%18:continue
        k=(p-t)//18
        b=(167*(37*t-p)-37*t*t+p*p)//(37*54)
        assert b<144
        ordered+=volume(6,k,b)
        for i in range(6):
            d=gcd(i,6)
            h=6//d
            if k%h==0:rotated+=volume(d,k//h,b//h)
    assert rotated%6==0
    return [ordered,rotated//6]


def one(t,n,ps,K):
    assert norm([t[6]]+[t[CL[j]%6]for j in range(1,37)])==n
    assert n%3 and ps==sorted(ps)
    while n%37==0:n//=37
    assert prod(ps)==n
    for p,e in Counter(ps).items():
        prime(p)
        d=order(p)
        f=d//gcd(6,d)
        assert e%f==0
        assert not (p%3==2 and d%4 and e//f%2)
    return check_choices(t,ps,K)


def terminal(book):
    for i,(a,b,c,u)in enumerate(TAIL):
        centers=[(x,y,1-x-y)for x,y in product((-3,-1,1,3),repeat=2)
                 if abs(1-x-y)<=3 and all((j-k)%4==0 for j,k in zip((x,y,1-x-y),(a,b,c)))]
        seen=[]
        for line in book['final'][i]:
            tag,num,x,y,z,*counts=line.split()
            assert tag=='center'and int(num)==i
            v=tuple(map(int,(x,y,z)))
            seen.append(v)
            n=(3*sum(h*h for h in v)-1)//8
            assert (u-n)%6==0
            weights=range((u-n)//6,-1,-3)
            total=sum(comb(18,h)*2**h for h in weights)
            fixed=sum(comb(6,h//3)*2**(h//3) for h in weights if h%3==0)
            raw,center,orbits,allowed,restored,good,actual,nonfixed=map(int,counts)
            assert raw==center==total and orbits*3==total+2*fixed
            assert actual==nonfixed==0
            assert good<=restored and allowed<=restored and allowed<=orbits
            if i!=1:assert not restored
        assert sorted(seen)==sorted(centers)
    assert [sum(int(line.split()[j])for line in book['final'][1])for j in (8,9,10)]==[15682,17274,598]


def verify():
    book=read()
    prime_data={int(p):v for p,v in book['symbols'].items()}
    assert len(prime_data)==4521
    used=set()
    live=[]
    assert len(book['levels'])==8
    for p,rows in zip(CASES,book['levels']):
        s=rows[-1].split()
        assert s[:2]==['done',str(p)]
        sizes=list(map(int,s[2:]))
        assert sizes[:2]==counts(p)
        assert sizes[4]==sum(sizes[5:9]) and sizes[8]==len(rows)-1
        seen=set();a=b=0
        for h,t,n,x,z,y in records(rows):
            assert h==p and t[-1]+6*sum(t[:-1])==p and all(v%3==0 for v in t[:-1])
            assert t[:6]==min(t[i:6]+t[:i]for i in range(6))
            assert tuple(t)not in seen
            seen.add(tuple(t))
            u=[-v for v in t[:-1]]+[167-t[-1]]
            used.update(k for k in x+y if eligible(k))
            c=one(t,n,x,prime_data);d=one(u,z,y,prime_data)
            a+=c;b+=d
            if c and d:live.append((p,t))
        print('Even powers',p,sizes[:5],sizes[8],a,b,flush=True)
    assert used==set(prime_data)
    assert live==[(43,[0]*6+[43]),(64,[-12,3,6,-12,3,6,100]),(67,[-6,-3,3,-6,-3,3,139])]
    terminal(book)


def replay(cache):
    book=read()
    for i,rows in zip(CASES,book['levels']):
        for name in ('even_powers','check_even_powers'):
            out=cache.job(name+'-'+str(i),[cache.compile(name),i],stdin=E/'cosines.txt')
            s=out.read_text().splitlines()
            assert sorted(s[:-1])+s[-1:]==rows
    table={int(p):v for p,v in book['symbols'].items()}
    P=sorted(k for k in table if order(k)!=4)
    assert len(P)==4490
    f=cache.folder/'even-primes.in'
    f.write_text(''.join(str(p)+'\n'for p in P))
    out=cache.job('even-symbols',[cache.compile('symbols')],stdin=f)
    assert out.read_text().splitlines()==[' '.join(map(str,[p,*table[p]]))for p in P]
    for p in set(table)-set(P):
        assert json.loads(json.dumps(quadratic.find(p)))==table[p]
    for i,lines in enumerate(book['final']):
        out=cache.job('even-columns-'+str(i),[cache.compile('even_columns'),i])
        assert out.read_text().splitlines()==lines
        check=cache.job('even-columns-check-'+str(i),[cache.compile('check_even_columns'),i])
        other=[]
        for s in lines:
            _,k,a,b,c,x,_,_,n,l,g,_,_=s.split()
            # At weight not divisible by three the action on nonempty
            # terminal lists has no stabilizer. Otherwise they are empty.
            other.append(' '.join(map(str,(k,a,b,c,x,3*int(n),3*int(l),3*int(g),0))))
        assert check.read_text().splitlines()==other


if __name__=='__main__':verify()
