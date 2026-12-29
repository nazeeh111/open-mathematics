"""Independent finite examples for the metric of a Legendre pair.

Uses only the Python standard library, with assertions enabled. The metric
backtracking search does not use the partition or affine theorem. Integers
and bit sets give separate autocorrelation checks on the sign words.
"""
from collections import Counter
from math import gcd, isqrt
from itertools import product
from random import Random

if not __debug__:raise RuntimeError('Enable assertions.')

A=(0,2,3,9,10,12,13,14,18,20,22,25,26,27,28,33,36,37,38,41,42,44)
B=(0,4,5,9,11,14,16,18,21,27,28,29,30,31,33,34,35,36,37,39,41,42)


def prime(n):
    return n>1 and all(n%k for k in range(2,isqrt(n)+1))


def order(u,q):
    return next(k for k in range(1,q)if pow(u,k,q)==1)


def test_lengths():
    # The last two tests exercise q = 7 and q > 9 when q^2 divides d_3.
    for l,q in [(5,19),(37,139),(197,739),(24709,7),(70309,11)]:
        n=9*l
        p=(n+1)//2
        assert prime(l) and prime(p) and p%8==7
        assert order(p,l)>1 and order(p%9,9)==6
        vals=[u for u in range(1,p)if 4*u%l==1]
        assert vals==[(t*l+1)//4 for t in (3,7,11,15)]
        assert vals[0]+vals[3]==vals[1]+vals[2]==p
        assert order(2,l)%2==0 and vals[2]%4==2
        assert pow(vals[3],(l-1)//4,l)==l-1
        assert prime(q) and order(q,l)%2==0 and vals[3]%q==0
        if l>197:assert vals[3]%(q*q)==0
        allowed=[c for c in range(10) if (c*l-p+1)%q==0]
        assert len(allowed)<=1 and (q!=7 or allowed==[5])
        print('Length',n,'prime',p,'candidates',vals,'divisor',q,'allowed counts',allowed)


def sequence(n,negative):
    assert len(set(negative))==len(negative) and set(negative)<=set(range(n))
    return [1-2*(j in negative)for j in range(n)]


def szekeres(n):
    q=2*n+1
    assert prime(q) and q%4==3
    g=next(k for k in range(2,q)if order(k,q)==q-1)
    sq={i*i%q for i in range(1,q)}
    def word(b):
        row=[(pow(g,2*j+b,q)-1)%q for j in range(n)]
        v=[1 if x in sq or x==0 else -1 for x in row]
        return v if sum(v)>0 else [-t for t in v]
    print('Prime field',q,'generator',g)
    return word(0),word(1)


def shifts(v):
    n=len(v)
    w=sum(1<<i for i,x in enumerate(v)if x<0)
    return [((w<<s)|(w>>(n-s)))&((1<<n)-1)for s in range(n)]


def audit(a,b):
    n=len(a)
    assert len(b)==n and sum(a)==sum(b)==1 and set(a+b)=={-1,1}
    x,y=shifts(a),shifts(b)
    assert len(set(x+y))==2*n
    for t in range(n):
        exact=sum(a[i]*a[i-t]+b[i]*b[i-t] for i in range(n))
        d=(x[0]^x[t]).bit_count()+(y[0]^y[t]).bit_count()
        assert exact==2*n-2*d==(2*n if t==0 else -2)
    k=[(x[0]&w).bit_count()for w in y]
    assert sum(t%2 for t in k)%4==0
    print('Length',n,'integer and bit counts agree at all',n,'lags')
    return x+y


def common(a,b):
    n=len(a)
    def centered(v):
        t=sum(j*s for j,s in enumerate(v))%n
        return [v[(j+t)%n]for j in range(n)],t
    x,u=centered(a)
    y,v=centered(b)
    for k in range(1,n):
        if gcd(k,n)>1:continue
        if all(x[k*i%n]==x[i]and y[k*i%n]==y[i]for i in range(n)):
            yield k,(1-k)*u%n,(1-k)*v%n


def rank(rows,modulus):
    assert prime(modulus)
    u=[list(v)for v in rows]
    r=0
    for j in range(len(u[0])):
        k=next((t for t in range(r,len(u))if u[t][j]%modulus),None)
        if k is None:continue
        u[r],u[k]=u[k],u[r]
        inv=pow(u[r][j],-1,modulus)
        for t in range(r+1,len(u)):
            c=u[t][j]*inv%modulus
            u[t]=[(x-c*y)%modulus for x,y in zip(u[t],u[r])]
        r+=1
    return r


def parity_check(gram):
    n=len(gram)//2
    parity=[[v%2 for v in row]for row in gram]
    counts=[sum(row)for row in parity]
    assert set(counts)=={42} and n==45
    assert all(sum(row[:n])==22 for row in parity[:n])
    r=22-20
    # The two signs of the layer indicator lie in the joint space.
    m=[[v-r*(i==j)for j,v in enumerate(row)]for i,row in enumerate(parity)]
    assert all(sum(row[:n])==sum(row[n:])for row in gram+m)
    assert rank(gram+m,101)==2*n-1
    print('Equal parity degrees',counts[0],'joint nullity one')


def automorphisms(gram):
    # Exact backtracking on the complete edge-coloured graph. There are
    # no restrictions on the vertex permutation besides the metric.
    n=len(gram)
    rows=[{}for _ in gram]
    for i,row in enumerate(gram):
        for j,k in enumerate(row):rows[i][k]=rows[i].get(k,0)|(1<<j)
    signatures=[Counter(r) for r in gram]
    allowed=[sum(1<<j for j,h in enumerate(signatures)if h==s)for s in signatures]
    ans=[-1]*n
    def assign(remaining):
        if not remaining:
            assert all(gram[i][j]==gram[ans[i]][ans[j]]for i,j in product(range(n),repeat=2))
            yield tuple(ans)
            return
        i=min(remaining,key=lambda k:remaining[k].bit_count())
        choices=remaining[i]
        while choices:
            b=choices&(-choices);choices-=b
            j=b.bit_length()-1
            new={}
            for k,v in remaining.items():
                if k==i:continue
                w=v&~b&rows[j].get(gram[i][k],0)
                if not w:break
                new[k]=w
            else:
                ans[i]=j
                yield from assign(new)
                ans[i]=-1
    yield from assign(dict(enumerate(allowed)))


def short():
    a,b=sequence(45,A),sequence(45,B)
    words=audit(a,b)
    g=[[(x&y).bit_count()for y in words]for x in words]
    parity_check(g)
    shuffle=list(range(90));Random(333).shuffle(shuffle)
    scrambled=[[g[i][j]for j in shuffle]for i in shuffle]
    found=set()
    for row in automorphisms(scrambled):
        h=[0]*90
        for i,j in enumerate(row):h[shuffle[i]]=shuffle[j]
        found.add(tuple(h))
    expected=set()
    multipliers=list(common(a,b))
    print('Multipliers and the two offsets',multipliers)
    for k,u,v in multipliers:
        for t in range(45):
            h=tuple(45*l+(k*i+d+t)%45 for l,d in enumerate((u,v))for i in range(45))
            expected.add(h)
    assert found==expected and len(found)==90
    print('Exhaustive isometries of the unlabelled metric',len(found))
    return g,shuffle


def main():
    test_lengths()
    short()
    a,b=szekeres(1773)
    audit(a,b)
    print('Length 1773 multipliers',list(common(a,b)))
    print('No length-333 signs are claimed.')


if __name__=='__main__':main()
