"""Check the unit sum at length 37 without any symmetry hypothesis.

The executable certificate is pure integer arithmetic on the columns,
the two cyclotomic rings and binary convolutions. No number field or
lattice reduction package is required. Run without Python optimization.
"""
from collections import Counter,defaultdict
from functools import cache
from itertools import product
from math import prod,gcd,comb,isqrt
from pathlib import Path
import json,sys

if not __debug__:raise RuntimeError('Enable assertions.')
HERE=Path(__file__).resolve().parent


def energy(v):return sum(i*i for i in v)
def mass(v):return sum(map(abs,v))


@cache
def labels():
    # Derive both totals from the original two triples of odd row sums.
    by=defaultdict(list)
    for i,j in product(range(-21,22,2),repeat=2):
        z=(i,j,1-i-j)
        by[energy(z)].append(z)
    allowed=defaultdict(set)
    for e,words in list(by.items()):
        for a,b in product(words,by.get(446-e,())):
            u=tuple((p+q)//2 for p,q in zip(a,b))
            if mass(u)>9:continue
            v=tuple((p-q)//2 for p,q in zip(a,b))
            assert sum(u)==1 and sum(v)==0 and energy(u)+energy(v)==223
            allowed[u].add(v)
    assert len(allowed)==24
    return dict(allowed)


def key(a):
    # Only occupied sites can be mapped to column 1 when minimizing
    # among the sparse tables. Sort the three entire rows as a common
    # permutation. A least sparse tuple is not assumed to be unique
    # as a labelled table.
    cols=[(j,c)for j,c in a if any(c)]
    choices=[]
    for j,_ in cols:
        if j==0:continue
        u=pow(j,-1,37)
        z=sorted((i*u%37,c)for i,c in cols)
        rows=sorted(zip(*(c for i,c in z)))
        choices.append(tuple((i,q) for (i,c),q in zip(z,zip(*rows))))
    return min(choices)


def candidates(bound):
    # A single active opposite pair, or two of cost four each.
    sums=labels()
    defs=[c for c in product(range(-3,4),repeat=3)if sum(c)==0]
    types=defaultdict(list)
    for p,q in product(defs,repeat=2):
        k=mass(p+q)
        if k and k<=8 and (p[1]+2*p[2]-q[1]-2*q[2])%3==0:
            types[k].append((p,q))
    assert {j:len(z)for j,z in types.items()}=={4:30,6:48,8:126}

    def placements(c,rest):
        for a,b in types.get(rest,()):
            yield [(0,c),(1,a),(36,b)]
        if rest==8:
            for a,b in types[4]:
                for p,q in types[4]:
                    for j in range(2,19):
                        yield [(0,c),(1,a),(36,b),(j,p),(37-j,q)]
    out=set()
    for c in product(range(-3,4),repeat=3):
        if sum(c)!=1:continue
        for a in placements(c,bound-mass(c)):
            if tuple(map(sum,zip(*(q for j,q in a)))) in sums:out.add(key(a))
    assert len(out)=={5:4,7:14,9:849}[bound]
    return out


def central():
    C=[u for u in labels() if max(map(abs,u))<=3]
    assert {tuple(sorted(c))for c in C}=={(0,0,1),(-1,0,2),(-3,2,2)}
    for c in C:
        t=334-(3*energy(c)-1)//2
        assert t in (333,327,309)
        if t==309:assert {abs(v[c.index(-3)])for v in labels()[c]}=={2}
    # A word at length 111 fixed on the four nine-cycles has a row
    # total of absolute value at most three or at least fifteen.
    small=[a for a in range(-21,22,2) if abs(a)<=3 or abs(a)>=15]
    possible={energy(u)for u in product(small,repeat=3) if sum(u)==1}
    assert not any(446-v in possible for v in possible)
    assert pow(3,9,37)==36 and pow(3,18,37)==1
    assert pow(103,6,111)==73 and pow(109,18,37)==36
    assert 16 in {pow(3,i,37)for i in range(36)}
    assert 16 in {pow(109,i,37)for i in range(36)}


def expand(data):
    a=[0]*111
    for i,s in data:
        assert 0<=i<111 and not a[i] and 1<=abs(s)<=3
        a[i]=s
    assert [sum(a[j::37])for j in range(37)]==[1]+[0]*36
    table=[(j,tuple(a[(37*t+75*j)%111]for t in range(3)))for j in range(37)]
    u=tuple(sum(a[t::3])for t in range(3))
    return a,key(table),labels()[u]


def prime_list(records):
    good={p for p in range(2,100001) if all(p%i for i in range(2,isqrt(p)+1))}
    for p,g,fs in records:
        assert p>100000 and p not in good and set(fs)<=good and prod(fs)==p-1
        assert 1<g<p and pow(g,p-1,p)==1
        assert all(gcd(p,pow(g,(p-1)//q,p)-1)==1 for q in set(fs))
        good.add(p)
    return good


def target(a):
    sparse=[(k,v)for k,v in enumerate(a)if v]
    terms=[334]+[0]*110
    for i,b in sparse:
        for j,c in sparse:terms[(j-i)%111]-=b*c
    return terms


def norm(t):
    # The integer norm via power traces, independent of the generator's
    # multiplication over a finite field.
    terms=[(j,v)for j,v in enumerate(t)if v]
    trace=[(3*(i%3==0)-1)*(37*(i%37==0)-1)for i in range(111)]
    power=[1]+[0]*110
    sums=[0];elem=[1]
    for n in range(1,37):
        power=[sum(v*power[i-j]for j,v in terms)for i in range(111)]
        u,r=divmod(sum(s*v for s,v in zip(power,trace)),2*3**n)
        assert not r
        sums.append(u)
        v,r=divmod(sum((-1)**(k-1)*elem[n-k]*sums[k]for k in range(1,n+1)),n)
        assert not r
        elem.append(v)
    return elem[36]


def valuation(n,p):
    assert n>0 and p>1
    e=0
    while n%p==0:e+=1;n//=p
    return e


@cache
def degree(p):
    return next(k for k in range(1,73)if pow(p,k,111)==1)


def cyclotomic():
    # Phi_37(X^3)/Phi_37(X) = (1+X^37+X^74)/(1+X+X^2).
    f=[]
    for i in range(73):
        f.append(int(i in (0,37))-sum(f[-2:]))
    assert all(sum(f[j]for j in (i-2,i-1,i) if 0<=j<len(f))==int(i%37==0)
               for i in range(75))
    return f


def reduce(v,f,p):
    assert f[-1]==1 and len(f)>=2
    d=len(f)-1
    w=list(v)+[0]*max(0,d-len(v))
    for i in range(len(w)-1,d-1,-1):
        u=w[i]%p
        if u:
            for k in range(d):w[i-d+k]=(w[i-d+k]-u*f[k])%p
    return tuple(a%p for a in w[:d])


def divides(v,f,p):return not any(reduce(v,f,p))


def verify_factors(t,p,polys):
    # Every monic degree-d divisor of Phi_111 at p is irreducible.
    assert p not in (3,37)
    d=degree(p)
    phi=cyclotomic()
    assert polys and len(set(map(tuple,polys)))==len(polys)
    for f in polys:
        assert len(f)==d+1 and all(0<=x<p for x in f)
        assert f[-1]==1 and divides(phi,f,p)and divides(t,f,p)
    return d*len(polys)


def conjugate(f,p):
    return tuple(x*pow(f[0],-1,p)%p for x in f[::-1])


def scalar(f,p,k):
    r,*rest=reduce([0]*k+[1],f,p)
    assert not any(rest)
    return r


def character(f,p):
    if p%37!=1:return 0
    z=scalar(f,p,75)
    assert z!=1 and pow(z,37,p)==1
    v=1
    for i in range(1,37):
        u=(pow(z,i,p)-1)*pow(z-1,-1,p)%p
        v=v*pow(u,pow(i,4,37),p)%p
    y=pow(v,(p-1)//37,p)
    return (len(f)-1)*next(j for j in range(37) if pow(z,j,p)==y)


# The relative norm lies in Z[w], with w^2+w+1=0. Read (a,b) as a+bw.
def mul(x,y):
    a,b=x;c,d=y
    return a*c-b*d,a*d+b*c-b*d


def star(x):
    a,b=x
    return a-b,-b


def norm2(x):
    a,b=x
    return a*a-a*b+b*b


def power(x,k):
    y=(1,0)
    for _ in range(k):y=mul(y,x)
    return y


@cache
def eisen(p):
    # Choose either primitive cube root, then find a generator of the
    # corresponding norm-p ideal. Only its integer norm and residue matter.
    assert p%3==1
    r=next(pow(i,(p-1)//3,p)for i in range(2,p)
           if pow(i,(p-1)//3,p)!=1)
    assert pow(r,3,p)==1 and r!=1
    a,b=(p,0),(-r,1)
    while b!=(0,0):
        u,v=mul(a,star(b));d=norm2(b)
        best=min(((u//d+i,v//d+j)for i,j in product((0,1),repeat=2)),
                 key=lambda z:norm2((u-d*z[0],v-d*z[1])))
        h,k=mul(best,b)
        rem=a[0]-h,a[1]-k
        assert norm2(rem)<d
        a,b=b,rem
    assert norm2(a)==p and (a[0]+a[1]*r)%p==0
    return a,r


def relative_at_two(x):
    # In F_2[z]/Phi_37, the sum of the quadratic residues is a cube
    # root w. Evaluate on all z^j with this SAME w, not on w^j.
    mask=(1<<37)-1
    def times(a,b):
        v=0
        while b:
            k=b&-b;b^=k
            v^=a<<(k.bit_length()-1)
        v=(v&mask)^(v>>37)
        return v^mask if v>>36 else v
    w=sum(1<<i for i in range(1,37) if pow(i,18,37)==1)
    if w>>36:w^=mask
    assert times(w,w)==w^1 and times(w,w^1)==1
    terms=[(i,(1,w,w^1)[i%3])for i,v in enumerate(x)if v%2]
    prodval=1
    for j in range(1,37):
        v=0
        for i,c in terms:v^=times(c,1<<(i*j%37))
        prodval=times(prodval,v)
    return next((i,j)for i,j in product(range(2),repeat=2)if prodval==i^(j*w))


def norm_options(a,q,f,V):
    # A vector of exponents at chosen primes of Z[w] above p=1 mod 3.
    assert q%2 and q%3
    bits=relative_at_two(a)
    residues={tuple(pow(r+s*i+t*i*i,36,37)for i in (10,26))for r,s,t in V}
    choices=[(u,())for u in product(range(-1,2),repeat=2)if norm2(u)==1]
    for p,k in f:
        if p%3==2:
            assert k%2==0
            add=[((p**(k//2),0),())]
        else:
            pi,r=eisen(p)
            add=[(mul(power(pi,i),power(star(pi),k-i)),((p,i),))for i in range(k+1)]
        choices=[(mul(z,t),u+v)for z,u in choices for t,v in add]
    keep=set()
    for (c,d),code in choices:
        assert norm2((c,d))==q
        if (c%2,d%2)!=bits:continue
        if ((c+10*d)%37,(c+26*d)%37)in residues:keep.add(code)
    return [dict(z)for z in sorted(keep)]


def pairs_for(t,q,f,fixed,parts):
    # Each pair is ordered by the coefficient vector beginning at
    # the constant term. Complete the support by counting degrees.
    assert not fixed and q%3
    primes={p:k for p,k in f if p!=37}
    pairs=[]
    for p,e,polys in parts:
        k=primes.pop(p)
        assert e==1 and p not in (3,37)
        assert verify_factors(t,p,polys)==2*k
        fs=list(map(tuple,polys))
        assert fs==sorted(fs)
        for g in fs:
            h=conjugate(g,p)
            assert h in fs and h!=g
            if g<h:
                assert (character(g,p)+character(h,p))%37==0
                pairs.append((p,h,g))
    assert not primes
    return pairs


def admissible(pairs,allowed):
    # The choice bit 1 means the lesser polynomial is used.
    covered=set()
    for sel in product((0,1),repeat=len(pairs)):
        val=Counter();sym=0
        for bit,(p,h,g)in zip(sel,pairs):
            f=g if bit else h
            sym+=character(f,p)
            if p%3==1:
                w=scalar(f,p,37)
                r=eisen(p)[1]
                assert w in (r,pow(r,2,p))
                val[p]+=(len(f)-1)*(w==r)
        if sym%37:continue
        if any(all(code[p]==v for p,v in val.items()) for code in allowed):covered.add(sel)
    return covered


def preimage(x):
    def require(ok,msg):
        if not ok:raise ValueError(msg)
    # Solve binary equations x*v = b together with the two zero margins.
    n=111
    equations=[sum((x[i-j]%2)<<j for j in range(n))|(1<<(n+i)) for i in range(n)]
    for m in (3,37):
        equations.extend(sum(1<<i for i in range(j,n,m)) for j in range(m))
    for j in range(n):
        a=next(k for k in range(j,len(equations)) if equations[k]>>j&1)
        equations[j],equations[a]=equations[a],equations[j]
        for k,u in enumerate(equations):
            if k!=j and u>>j&1:equations[k]^=equations[j]
    require(all(r%(1<<n)==1<<j for j,r in enumerate(equations[:n])),'unique binary preimage')
    def weight(b):
        mask=sum((u%2)<<j for j,u in enumerate(b))
        v=[((r>>n)&mask).bit_count()%2 for r in equations[:n]]
        require(all(sum(v[i::d])%2==0 for d in (3,37) for i in range(d)),'binary margins')
        require(all((sum(x[i-j] for j,r in enumerate(v) if r)-b[i])%2==0
                    for i in range(n)),'binary convolution')
        return sum(v)
    return weight



def check_vectors(x,q,pairs,valid,proof):
    weight=preimage(x)
    gaps=[]
    e=valuation(q,37)
    assert q%3 and e<36 and len(valid)==len(proof)>0
    for choices,b in zip(valid,proof):
        assert len(b)==111 and all(type(i) is int for i in b)
        for m in (3,37):assert all(sum(b[t::m])==0 for t in range(m))
        assert all((b[t]-b[t-37])%3==0 for t in range(111))
        for i in range(1,e+1):
            for t in range(3):assert sum(comb(j%37,i)*b[j] for j in range(t,111,3))%37==0
        for bit,(p,h,g)in zip(choices,pairs):assert divides(b,g if bit else h,p)
        gap=(334-mass(x)**2)*weight(b)-energy(b)
        assert gap>0
        gaps.append(gap)
    return gaps


def process(row,known,todo):
    data,q,mode,*items=row
    x,k,V=expand(data)
    h=mass(x)
    todo[h].remove(k)
    t=target(x)
    assert q==norm(t) and q>0
    if mode=='order':
        p,=items
        assert p in known and p not in (3,37)
        v=valuation(q,p)
        assert v>0 and pow(p,v,111)!=1
        return h,mode,[]
    if mode=='fixed':
        p,polys=items
        assert p in known and p%111==110
        assert verify_factors(t,p,polys)>valuation(q,p)
        return h,mode,[]
    f,*rest=items
    assert f and len(dict(f))==len(f) and all(p in known and k>0 for p,k in f)
    assert prod(p**k for p,k in f)==q
    assert all(pow(p,k,111)==1 for p,k in f if p not in (3,37))
    vals=norm_options(x,q,f,V)
    if mode=='norm':
        assert not rest and not vals
        return h,mode,[]
    assert mode in ('symbol','vectors')and vals
    fixed,parts,claimed,*tail=rest
    pairs=pairs_for(t,q,f,fixed,parts)
    true=admissible(pairs,vals)
    assert len(claimed)==len(true)and set(map(tuple,claimed))==true
    if mode=='symbol':
        assert not tail and not true
        return h,mode,[]
    vecs,=tail
    return h,mode,check_vectors(x,q,pairs,claimed,vecs)


def verify(path):
    book=json.loads(path.read_bytes())
    known=prime_list(book['primes'])
    central()
    sizes=(5,7,9)
    todo={h:candidates(h) for h in sizes}
    print('Noncentral classes by mass',{h:len(v)for h,v in todo.items()},flush=True)
    stats=defaultdict(Counter)
    gap=defaultdict(list)
    for j,z in enumerate(book['cases']):
        h,m,g=process(z,known,todo)
        stats[h][m]+=1
        if g:gap[h].extend(g)
        if (j+1)%100==0:print('Checked',j+1,flush=True)
    assert not any(todo.values())
    for h in sizes:
        print('Mass',h,dict(stats[h]),'vectors',len(gap[h]),
              'smallest gap',min(gap[h],default=None),flush=True)
    assert stats[5]==dict(order=2,vectors=1,fixed=1)
    assert stats[7]==dict(fixed=2,order=5,symbol=2,vectors=3,norm=2)
    assert len(gap[5])==2 and min(gap[5])==9486
    assert len(gap[7])==8 and min(gap[7])==6672
    assert stats[9]==dict(order=521,symbol=116,norm=112,fixed=83,vectors=17)
    assert len(gap[9])==35 and min(gap[9])==4232
    assert len(book['primes'])==3713
    print('Prime certificates',len(book['primes']),flush=True)
    return stats,gap


if __name__=='__main__':
    verify(HERE/'units.json')
