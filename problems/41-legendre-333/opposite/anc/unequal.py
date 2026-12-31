"""Few unequal opposite pairs. Verify the two even remainders jointly."""
from itertools import product,permutations
from collections import Counter
from math import prod,comb,gcd
import check_axes as C
import central
if not __debug__:raise RuntimeError("Enable assertions.")


def ac(x):return tuple(sum(s*x[(i+h)%len(x)]for i,s in enumerate(x))for h in range(len(x)))


def odd(a):
    u=[0]*37
    for j in a:u[j]+=1;u[-j]-=1
    assert 2*len(a)==sum(map(abs,u))
    return u


def order_three():
    possibilities={}
    for a,b in product(range(-9,10),repeat=2):
        for j,k in central.row_options(a,b):
            if abs(j)+abs(k)>3:continue
            key=tuple(sorted((abs(j),abs(k))))
            possibilities.setdefault(key,set()).add((a,b)if abs(j)<abs(k)else(b,a))
    assert possibilities=={(0,2):{(-5,7),(7,-5)},(0,3):{(-1,-8)},(1,2):{(-4,-7)}}
    for (j,k),pairs in possibilities.items():
        for a,b in pairs:
            sums=(1-2*a,a-j,a+j,1-2*b,b-k,b+k)
            assert any(all((s-t)%18 for t in (-3,-1,1,3))for s in sums)
    for n,ps in [(668,[2,167]),(656,[2,41]),(641,[641]),(653,[653])]:
        for p in ps:
            assert all(p%d for d in range(2,p))
            while n%p==0:n//=p
            assert any(pow(p,k,37)==16 and pow(p,k,3)==1 and
                       (p==2 or pow(p,k,4)==1) for k in range(1,73))
        assert n==1
    assert pow(167,2,37)!=1 and len({pow(167,2*k,37) for k in range(18)})==18
    return possibilities


def exclude_three():
    # A row difference of six forces all three unit errors in the
    # same side of the two nonzero classes, up to reversal.
    def spectra(r,u):
        # e[0]+2e[3]=1-2r and e[1]+e[2]+e[4]=r.
        out=Counter()
        for x,y,z in product(range(-17,18),repeat=3):
            w=r-x-y
            if abs(w)>17:continue
            a=1-2*(r+z)
            if a*a+2*(x*x+y*y+z*z+w*w)>594:continue
            even=(a,x,y,z,w,w,z,y,x)
            if not all((p+q)%2 for p,q in zip(even,u)):continue
            c=ac([p+q for p,q in zip(even,u)])
            if c[0]<=585:out[c]+=1
        return out
    second=spectra(-1,[0]*9)
    patterns=total=0
    for a,b in product(range(4),repeat=2):
        c=3-a-b
        if c<0:continue
        x=[0,a,-c,0,b,-b,0,c,-a]
        first=spectra(-8,x)
        patterns+=1;total+=sum(first.values())
        for e in first:assert (594-e[0],*[-74-v for v in e[1:]])not in second
    assert patterns==10
    print('Nine rows, absolute difference parameters 0 and 3',patterns,total,sum(second.values()))


def central_mixed(primes):
    opts=order_three()
    exclude_three()
    # Noncentral pair of columns costs two. At most one further
    # unequal pair can survive in column zero, in either word.
    remain=Counter()
    for a in permutations((-1,0,1)):
        for x,y in product(range(-1,2),repeat=2):
            if abs(x)+abs(y)>1:continue
            h=tuple(sorted([abs(x+a[1]-a[2]),abs(y)]))
            if h not in opts or h==(0,3):continue
            v=[0]*111;w=[0]*111
            v[37]=x;v[74]=-x;w[37]=y;w[74]=-y
            for t,s in enumerate(a):
                j=(37*t+75)%111
                v[j]=s;v[-j]=-s
            remain[exact_norm(v,w)]+=1
    assert {prod(f)**2 for f in mixed_factors}<=set(remain)
    for n in list(remain):
        if n%887==0:
            assert gcd(n//887,887)==1 and 887%4==3
            continue
        f=next(q for q in mixed_factors if prod(q)**2==n)
        assert set(f)<=primes and len(set(f))==len(f)
        vals=[(1,0),(-1,0),(0,1),(0,-1)]
        for p in f:
            d=next(j for j in range(1,37)if pow(p,j,111)in (1,110))
            assert 2%d==0
            if p%4==3:z=[(p,0)]
            else:
                u,r=C.gaussian(p)
                z=[C.mul(C.powi((u,r),i),C.powi((u,-r),2-i)) for i in range(0,3,d)]
            vals=[C.mul(u,v)for u,v in product(vals,z)]
        for u,r in vals:
            assert u*u+r*r==n
            assert not ((u%37,r%37)==(1,0) and (u%3,r%3)==(2,0))
    assert len(remain)==3
    print('One pair of noncentral columns',sorted(remain.items()))


mixed_factors=[
    [828887298467,13014771326801,51147574363433578172556307],
    [1313723,12081596537623,29152629099683,1294046913619752667]
]


def exact_norm(v,w):
    # Multiplication by T on the real orbit sums at order 111.
    t=[668*(j==0)-p-q for j,(p,q)in enumerate(zip(ac(v),ac(w)))]
    units=[i for i in range(1,111) if i%3==1 and i%37]
    assert len(units)==36
    M=[[sum(t[(u-j)%111]-t[(37-j)%111]-t[(75*u-j)%111]+t[-j]for j in (k,-k))
         for k in units]for u in units]
    # This basis is not orthogonal, so retain the whole matrix.
    divisor=1
    for j in range(35):
        p=M[j][j];assert p
        for i in range(j+1,36):
            for k in range(j+1,36):
                M[i][k]=C.exact(M[i][k]*p-M[j][k]*M[i][j],divisor)
        divisor=p
    return M[35][35]


def turn(v):
    return tuple(sorted((2*i+18)%37-18 for i in v))


def negate(v):return tuple(-i for i in reversed(v))


def orbit(a,b):
    out=set()
    for j in range(36):
        for x,y in product((a,negate(a)),(b,negate(b))):
            out.add((x,y));out.add((y,x))
        a,b=turn(a),turn(b)
    return out


def sizes(cases,limit=4):
    num=Counter();seen=set()
    assert len({pow(2,i,37)for i in range(36)})==36
    for key,row in cases:
        a,b=map(tuple,key)
        C.valid(a);C.valid(b)
        d=len(a)+len(b);assert 1<=d<=limit
        orb=orbit(a,b)
        assert min(orb)not in seen
        seen.add(min(orb));num[d]+=len(orb)
    for k in range(1,limit+1):
        assert num[k]==sum(comb(36,i)*comb(k-1,i-1)*2**i for i in range(1,k+1))
    print('All signed odd parts',sorted(num.items()))


def options(x,y,n,f):
    # Here the denominator at column zero is one. All factorizations
    # reaching this step have 2-adic valuation zero, eighteen, or thirty-six.
    k=dict(f).get(2,0)
    assert k in (0,18,36)
    s=2**(k//18)
    bits=C.shift_norm(x,y)if k==0 else None
    out=set()
    vals=[(1,0),(-1,0),(0,1),(0,-1)]
    for p,e in f:
        if p==2:continue
        if p%4==3:
            assert e%2==0
            z=[(p**(e//2),0)]
        else:
            assert p!=37
            d=next(j for j in range(1,19)if pow(p,j,37)in (1,36))
            assert e%d==0
            a,b=C.gaussian(p)
            z=[C.mul(C.powi((a,b),j),C.powi((a,-b),e-j))for j in range(0,e+1,d)]
        vals=[C.mul(g,h) for g,h in product(vals,z)]
    for a,b in vals:
        assert (a*a+b*b)*s**18==n
        if bits and (a%2,b%2)!=bits:continue
        if (a%37,b%37)!=((1,0) if k==18 else (0,31)):continue
        out.add(tuple(sorted((abs(a),abs(b)))))
    return s,sorted(out)


def cosines(x):
    weights=[0]*37
    for j,w in enumerate(x,1):
        for h in range(1-j,j,2):weights[h]+=w
    assert all(weights[i]==weights[-i]for i in range(37))
    return [t-weights[0]for t in weights[1:19]]


def check(key,row,primes):
    a,b=key
    x,y=odd(a),odd(b)
    M=C.matrix([668*(i==0)-u-v for i,(u,v)in enumerate(zip(ac(x),ac(y)))])
    n=C.det(M)
    if type(row)is int:
        assert row>0 and n%row==0 and gcd(row,n//row)==1 and row%4==3
        return 'divisor',[]
    if len(row)==3:
        tag,p,k=row
        assert tag=='fixed' and p in primes and n%p**k==0 and n%p**(k+1) and C.fixed(M,p,k)
        return 'inert',[]
    f,wits=row
    assert len(f)==len(dict(f)) and all(p in primes and e>0 for p,e in f)
    assert prod(p**e for p,e in f)==n and n%37
    s,opts=options(x,y,n,f)
    assert opts==[tuple(q)for q,v in wits]
    if not opts:return 'residue',[]
    bound=668-4*(len(a)**2+len(b)**2)
    A=[[C.exact(x,s)for x in r]for r in M]
    gaps=[]
    for (p,q),witness in wits:
        for keep,tests,v in C.branches(A,[(r,e)for r,e in f if r!=2],p,q,witness):
            assert len(v)==36 and all(type(t)is int for t in v)
            C.check_membership(A,keep,p,q,v[:18],v[18:])
            for r,rows in tests:assert all(k%r==0 for k in C.times(rows,v))
            u,w=cosines(v[:18]),cosines(v[18:])
            # The value of beta at z=1 can be read in either basis.
            i,j=2*sum(u)%37,2*sum(w)%37
            assert (i,j)==tuple(sum(h*t for h,t in enumerate(r,1))%37 for r in (v[:18],v[18:]))
            if s==1:i,j=19*(i+j)%37,19*(j-i)%37
            elif s==4:i,j=(i-j)%37,(i+j)%37
            low=(i*(37-i)+j*(37-j))//2
            if s<4:
                d=C.support(x,y,s==2,u,w)
                low=max(low,d*(37-2*d))
            if s==1:low=max(low,C.split_bound(x,y,u,w))
            size=37*C.norm(u+w)-2*(sum(u)**2+sum(w)**2)
            delta=bound*low-s*size
            assert delta>0
            gaps.append(delta)
    return 'multiple',gaps


def verify(data,primes,limit=4):
    central_mixed(primes)
    sizes(data,limit)
    counts=Counter();gaps=[]
    norms=splits=0
    for i,(k,row) in enumerate(data,1):
        tag,g=check(k,row,primes)
        counts[sum(map(len,k)),tag]+=1;gaps.extend(g)
        if tag=='multiple':
            norms+=len(row[1])
            splits+=sum(type(v)is dict for q,v in row[1])
        if i%800==0:print('Verified',i,flush=True)
    print('Gaussian choices with vectors',norms,'of which subdivided',splits)
    print('Odd part tests',sorted(counts.items()),'witnesses',len(gaps),'least gap',min(gaps))
    return counts


if __name__=='__main__':
    import argparse,ec_proofs,json,lzma
    from pathlib import Path
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--limit',default=4,type=int,choices=[3,4])
    level=p.parse_args().limit
    path=Path(__file__).with_name('unequal'+('-4'if level==4 else '')+'.json.xz')
    data=json.loads(lzma.decompress(path.read_bytes()))
    assert data['kind']=='odd' and data.get('limit',3)==level
    print('Prime proofs',len(data['primes']),Counter(p[1]for p in data['primes']),flush=True)
    verify(data['columns'],ec_proofs.proven(data['primes']),limit=level)
    print('Checked',len(data['columns']),'nonzero odd profiles through cost',level)
    if level==4:print('For zero cost through four also run run_rows.py.')
    else:print('At least four unequal opposite pairs are necessary.')
