"""All order-111 cases above two symmetric column sums."""
from collections import Counter
from itertools import product, permutations
from math import prod,gcd,isqrt
from pathlib import Path
import json,lzma,ec_proofs
import unequal as U
import check_axes as C
if not __debug__:raise RuntimeError('Enable assertions.')
HERE=Path(__file__).resolve().parent

def magnitude(v):
    return sum(abs(k) for k in v)

def canonical(x,y,marks):
    labels=[]
    for u,j,*v in marks:
        for z in [1,-1]:
            scale=z*pow(j,-1,37)
            for t in [1,-1]:
                def transform(side,bias):
                    pieces=[]
                    for a,col,q,b,c in marks:
                        if side!=a:continue
                        s=(scale*col+18)%37-18
                        if s<0:q,b,c=-q,-c,-b
                        if t<0:b,c=c,b
                        pieces.append((abs(s),q,b,c))
                    data=(t*bias,*sorted(pieces))
                    rev=(-data[0],*((j,-q,-b,-c)for j,q,b,c in data[1:]))
                    return min(data,rev)
                labels.append(tuple(sorted([transform(0,x),transform(1,y)])))
    return min(labels)

def possible(cases3):
    # All odd triples of sum one permitted by the combined energy.
    opts=set()
    for j,k in product(range(5),repeat=2):
        if j+k>4:continue
        for u,v in product(range(-9,10),repeat=2):
            if (u+j)%2 and (v+k)%2 and (1-2*u)**2+(1-2*v)**2+2*(u*u+v*v+j*j+k*k)==446:
                opts.add(tuple(sorted([j,k])))
    assert opts==set(cases3)
    return opts

def generate():
    # Common scaling sends some active column to +1. Allow every
    # nonzero signed triple there. The other column can be the same
    # column in the other word.
    triples=[v for v in product(range(-2,3),repeat=3)if sum(v)==0 and 0<magnitude(v)<=4]
    assert len(triples)==18
    singles=[(0,1,*v) for v in triples]
    for a in singles:
        yield (a,)
        if magnitude(a[2:])>2:continue
        for i,j in product(range(2),range(1,19)):
            if not i and j==1:continue
            for v in set(permutations((-1,0,1))):yield a,(i,j,*v)

def words(x,y,marks):
    a,b=([0]*111 for i in range(2))
    for u,w in [(x,a),(y,b)]:w[37]=u;w[74]=-u
    for i,j,p,q,r in marks:
        w=b if i else a
        for t,v in enumerate([p,q,r]):
            k=(75*j+37*t)%111
            assert w[k]==w[-k]==0
            w[k]=v;w[-k]=-v
    assert all(sum(w[j::37])==0 for w in (a,b)for j in range(37))
    return a,b

def small():
    # With the half-difference 3, having no opposite errors in the
    # other word leaves at most one extra in class 0 modulo 3.
    # One of the three signs in classes 1 and 2 cannot cancel unless
    # the half-difference drops. All order-nine possibilities follow.
    def powers(r,u):
        out=set()
        for a,b,c in product(range(-17,18),repeat=3):
            d=r-a-b;e=1-2*(r+c)
            if e*e+2*(a*a+b*b+c*c+d*d)>585:continue
            w=[x+y for x,y in zip((e,a,b,c,d,d,c,b,a),u)]
            if not all(x%2 for x in w):continue
            out.add(U.ac(w)[:5])
        return out
    B=powers(-1,[0]*9)
    checked=0
    for a,b,k in product(range(4),range(4),range(-1,2)):
        c=3-a-b
        if c<0:continue
        for t in powers(-8,[0,a,-c,k,b,-b,-k,c,-a]):
            assert tuple((594 if i==0 else -74)-r for i,r in enumerate(t)) not in B
        checked+=1
    assert checked==30

def catalogue():
    opts=possible(U.order_three())
    out={}
    for marks in generate():
        rem=4-sum(magnitude(v[2:])for v in marks)
        for x,y in product(range(-rem,rem+1),repeat=2):
            if abs(x)+abs(y)>rem:continue
            a,b=words(x,y,marks)
            weights=tuple(sorted([abs(sum(z[1::3]))for z in (a,b)]))
            if weights not in opts:continue
            if weights==(0,3):
                # small() forces exactly three discrepancies in this
                # word, and one in the other word. A single discrepancy
                # with all column sums zero must lie over column zero,
                # and its residue modulo three must be zero.
                if sorted([magnitude(a),magnitude(b)])!=[0,6]:continue
            key=canonical(x,y,marks)
            if key not in out:out[key]=(x,y,marks)
    return out

def fixed(n,a,b):
    if n%223**2 or n%223**3==0:return False
    t=[668*(i==0)-p-q for i,(p,q) in enumerate(zip(U.ac(a),U.ac(b)))]
    assert all(223%k for k in range(2,15))
    assert len({pow(9,j,223)for j in range(111)})==111 and pow(9,111,223)==1
    roots=sum(sum(v*pow(9,k*j,223)for j,v in enumerate(t))%223==0 for k in range(1,111) if gcd(k,111)==1)
    return roots>2

def table(path):
    f=path.read_text().splitlines()
    check={}
    for row in f[1:]:
        i,x,y,m,*args=map(int,row.split())
        assert m in (1,2) and len(args)==5*m
        marks=[args[j:j+5] for j in range(0,5*m,5)]
        assert all(side in (0,1) and 1<=j<=18 and p+q+r==0 and abs(p)+abs(q)+abs(r)>0
                   for side,j,p,q,r in marks)
        assert len(set((s,j)for s,j,*v in marks))==m
        assert abs(x)+abs(y)+sum(magnitude(v[2:])for v in marks)<=4
        a,b=words(x,y,marks)
        key=canonical(x,y,marks)
        assert key not in check
        check[key]=i
    assert len(set(check.values()))==len(check)==int(f[0])
    return check

def audit(data,lookup,known,check):
    counts=Counter()
    for key,n in data.items():
        a,b=words(*lookup[key])
        if n in known:tag='previous'
        elif n in check['divisor']:
            d=check['divisor'][n]
            assert d>0 and d%4==3 and n%d==0 and gcd(d,n//d)==1
            tag='divisor'
        elif fixed(n,a,b):tag='rank'
        elif key in check['rows']:
            check['rows'].pop(key);tag='rows'
        else:raise ValueError((key,n))
        counts[tag]+=1
    assert not check['rows'] and set(check['divisor'])<=set(data.values())
    return counts


divisors=[223,887,1999,2663,4219,6659,7103,13099,18427,32191,82139,769231,1819067,5090988935933267,7769026515322027]
def verify(here=HERE):
    # The two reused Gaussian cases are among three earlier norms.
    smaller=json.loads(lzma.decompress((here/'unequal.json.xz').read_bytes()))
    assert smaller['kind']=='odd'
    U.central_mixed(ec_proofs.proven(smaller['primes']))
    # The other cases need at most one small divisor or a rank count,
    # except for the cases supplied to the integer enumeration.
    small()
    a=catalogue()
    data={key:U.exact_norm(*words(*z)) for key,z in a.items()}
    assert len(a)==len(set(data.values()))==42
    checked={prod(v)**2 for v in U.mixed_factors}
    assert checked<=set(data.values())
    ds={n:next(d for d in divisors if n%d==0 and gcd(d,n//d)==1)
        for n in data.values()if any(n%d==0 and gcd(d,n//d)==1 for d in divisors)}
    counts=audit(data,a,checked,{'divisor':ds,'rows':table(here/'rows.in')})
    assert counts==Counter(previous=2,rank=3,rows=12,divisor=25),counts
    print('Order-111 cases with active noncentral columns',sorted(counts.items()),flush=True)
    return counts

if __name__=='__main__':verify()
