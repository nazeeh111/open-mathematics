"""Length 170 normalized unit folds in centered cyclic coordinates."""
import argparse
from math import prod
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from golay_support import product, remainder, inverse, star
from even_factors import quotient, factors_squarefree

P = 85
N = P//2
H = (1<<P)-1
K = (1<<P)+1
CONFIG = {16: (31,31,31,31,15,15,3), 13:(509,509,7,7,3), 38:(509,509,7,7,3)}

def perm(c,u):
    return sum(((c>>i)&1)<<(u*i%85) for i in range(P))

def shift(z,n):
    return remainder(z<<(n%P), K)

def rev(z):
    return (z&1) | (star(z>>1,P-1)<<1)

def circle(x,y):
    return remainder(product(x,y),K)

def table(u):
    generators=[]
    for f in sorted(factors_squarefree(H)):
        fr=star(f,f.bit_length())
        if f>fr:
            continue
        q=quotient(K,f)
        idem=product(q,inverse(remainder(q,f),f))
        degree=f.bit_length()-1
        order=(1<<(degree//2 if fr==f else degree))-1
        for base in range(2,1<<degree):
            if base==f:
                continue
            a=1
            seq=[]
            while a not in seq:
                seq.append(a)
                a=remainder(product(a,base),f)
            if len(seq)==order and a==1:
                break
        else:
            raise ValueError("no generator")
        def component(a):
            z=circle(idem,seq[a%order])
            return z if fr==f else z^rev(z)
        row=[(component(i-order//2),component(order//2-i)) for i in range(order)]
        assert all(rev(d)==d and rev(e)==e for d,e in row)
        assert all(circle(d,e)==component(0) for d,e in row)
        assert len(set(d for d,_ in row))==order
        generators.append(row)
    rows=sorted(generators,key=len,reverse=True)
    assert tuple(map(len,rows))==(255,255,255,255,15,15,3)
    choices = []
    for r in rows:
        if any(pair[0] == perm(r[len(r)//2][0],u) for pair in r):
            choices.append([(a,b) for a,b in r if perm(a^b,u)==a^b])
        else:
            # Merge the orbit with its distinct image.
            if any(a==r[len(r)//2][0]^perm(r[len(r)//2][0],u)
                   for w in choices for a,b in w if a==b):
                continue
            s=set()
            for a,b in r:
                s.add((a^perm(a,u),b^perm(b,u)))
                s.add((a^perm(b,u),b^perm(a,u)))
            small=sorted((a,b) for a,b in s if a<b)
            choices.append(small+[(a,b) for a,b in s if a==b]+[(b,a) for a,b in reversed(small)])
    rows=sorted(choices,key=len,reverse=True)
    assert tuple(map(len,rows))==CONFIG[u]
    for row in rows:
        assert len({a for a,b in row})==len(row)
        assert row==[(b,a) for a,b in reversed(row)]
        for a,b in row:
            assert rev(a)==a and rev(b)==b
            assert circle(a,b)==row[len(row)//2][0]
            assert perm(a^b,u)==a^b
    for r in rows:
        for s in rows:
            if r is not s:
                assert circle(s[0][0],r[0][0])==0
    assert fold(prod(CONFIG[u])//2,rows)==(1,1)
    return rows

def fold(x,rows):
    d=e=H
    for r in rows:
        x,i=divmod(x,len(r))
        d^=r[i][0]
        e^=r[i][1]
    assert x==0 and circle(d,e)==1
    return d,e

def representative(d,u,other=False):
    l=((1<<(N+1))-2)
    odd=sum(1<<i for i in range(P) if (i if i<=N else i-P)%2)
    a=circle(d,u^(rev(l) if other else l))^(d&odd)
    half=shift(a,N)
    return shift(d,N)^half^(half<<P)

def rhs(s,t):
    f=product(s,t)^product(H|(H<<P),s&t)^(1<<(2*P-1))
    return ((f>>(2*P))^(f>>(3*P)))&((1<<N)-1)

def mat(d,e):
    v=[0]+[(1<<i)|(1<<(P-i)) for i in range(1,N+1)]
    a=[rhs(representative(d,x),representative(e,x,True)) for x in v]
    return [a[0]]+[x^a[0] for x in a[1:]]

def check(x,r):
    from folded_lift import lift,parity_pairs
    from random import Random
    rng=Random(x)
    d,e=fold(x,r)
    m=mat(d,e)
    j=(1<<(2*P))-1
    s=representative(d,0)
    t=representative(e,0,True)
    assert s^star(s,2*P)==j and t^star(t,2*P)==j
    assert remainder(product(s,t)^(1<<(2*P-1)),j)==0
    def sym(z):
        return (z<<1)|(rev(z<<1))
    for _ in range(10):
        u=rng.randrange(1<<N)
        a=representative(d,sym(u))
        b=representative(e,sym(u),True)
        assert a^star(a,2*P)==j and b^star(b,2*P)==j
        assert remainder(product(a,b)^(1<<(2*P-1)),j)==0
        z=m[0]
        for i in range(N):
            if (u>>i)&1:z^=m[i+1]
        assert rhs(a,b)==z
    piv={}
    for v in m[1:]:
        while v:
            i=v.bit_length()
            if i not in piv:
                piv[i]=v
                break
            v^=piv[i]
    z=m[0]
    while z and z.bit_length() in piv:
        z^=piv[z.bit_length()]
    ref=lift(P,shift(d,N))
    assert (not z,N-len(piv))==ref[:2],(x,ref[:2],not z,N-len(piv))
    return ref[:2], list(parity_pairs(P,shift(d,N)))

if __name__ == '__main__':
    from random import Random
    if not __debug__:
        raise ValueError("Run with assertions enabled")
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("u",choices=list(CONFIG),type=int)
    cli.add_argument("output",type=Path)
    cli.add_argument("--samples",type=int,default=5)
    args=cli.parse_args()
    rows=table(args.u)
    UNITS = prod(CONFIG[args.u])
    HALF = UNITS//2
    ORBITS = HALF+1
    with args.output.open('w') as out:
        for row in rows:
            for d,e in row:print(f"{d>>64:x} {d%(1<<64):x} {e>>64:x} {e%(1<<64):x}",file=out)
    print(ORBITS,UNITS,flush=True)
    rng=Random(170)
    for x in [0,HALF,UNITS-1]+[rng.randrange(UNITS) for _ in range(args.samples)]:
        print(x,check(x,rows))
