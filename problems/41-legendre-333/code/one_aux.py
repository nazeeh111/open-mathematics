"""Jacobi witnesses for one rational prime, and the four special residue classes."""
from functools import cache
from itertools import product
from pathlib import Path
import json
import cubic_symbols as cyc
import one_symbols as sym

if not __debug__:
    raise SystemExit('Enable assertions.')
E=Path(__file__).resolve().parents[1]/'evidence'


def check_row(line):
    p,q,c,_,u,*v=map(int,line.split())
    assert p in (73,593,1259,1999,2591,3923)and cyc.prime(p)
    d=cyc.period(p)
    assert d<=2 and q==p**d and pow(c,(p-1)//2,p)==p-1
    assert len(v)==333 and sum(v)==q-2 and min(v)>=0
    def mul(a,b):
        i,j=divmod(a,p)
        k,l=divmod(b,p)
        return (j*l+c*i*k)%p+p*((i*l+j*k)%p)
    a=[1]
    for _ in range(333):a.append(mul(a[-1],u))
    assert a.pop()==1 and len(set(a))==333
    b=[sum(t*v[i-k]for i,t in enumerate(v))for k in range(333)]
    b[0]-=q
    assert not any(cyc.canonical(b))
    for j in cyc.U:
        x=sum(t*(a[i*j%333]%p)for i,t in enumerate(v))%p
        y=sum(t*(a[i*j%333]//p)for i,t in enumerate(v))%p
        assert (x==y==0)==any(j*pow(p,i,333)%333<=166 for i in range(d))
    return p,v


@cache
def vectors():
    rows=(E/'one-jacobi.txt').read_text().splitlines()
    v=dict(check_row(line)for line in rows)
    assert len(rows)==len(v)==6
    return v


@cache
def tests(p,m):
    if p not in vectors():return ()
    v=vectors()[p]
    # Use the product over all units. Keep a weight only when
    # the character on the trit rotation could be nontrivial.
    result=[]
    keys=[(10,i)for i in ((0,1)if m==1 else (2,6,8,10,11,13))]
    if m==2:keys.append((112,2))
    for a,b in keys:
        d,j,l,t,r,x,y=cyc.RULES[a,b]
        assert t==1
        cyc.character(a,b)
        assert pow(x,3,r)==(1 if m==1 else r-1)
        assert pow(y,18,r)==(r-1 if m==1 else 1)
        i,k=cyc.U[p%333]
        if pow(x,i,r)*pow(y,k,r)%r!=1:continue
        q,z=cyc.auxiliary(r,int(b==6))
        assert q!=p
        w=1
        for h,(i,k)in cyc.U.items():
            f=sum(u*z[h*j%333] for j,u in enumerate(v))%q
            assert f
            w=w*pow(f,pow(x,i,r)*pow(y,k,r)%r,q)%q
        if pow(w,(q-1)//r,q)!=1:result.append((r,x,y))
    return tuple(result)


def reject(labels,row,g,m):
    terms=[(t,c)for t,c in zip(labels,row,strict=True) if any(c)]
    ps={t[0]for t,c in terms}
    if len(ps)!=1:return False
    p=ps.pop()
    if any(t[2]<0 for t,c in terms):return False
    for r,x,y in tests(p,m):
        b=pow(x,2*g,r)*pow(y,24,r)%r
        if b==1:continue
        val=sum(pow(x,2*i,r)*pow(y,j,r)*(b*u+b*b*v)
                for (_,j,i,_),(u,v)in terms)
        if val%r:return True
    return False


def one_triple(r,b):
    assert (1+b+b*b)%r==0
    assert all(a==u==v for a,u,v in product((-1,0,1),repeat=3)
               if (a+b*u+b*b*v)%r==0)


@cache
def special_data():
    return cyc.Symbols(json.loads((E/'pure-37.json').read_bytes()))


@cache
def kummer(p):
    z=sym.root(p,37)
    a=1
    g=0
    for i in range(1,37):
        y=pow(z,i,p)
        a=a*pow(1-y,i**4%37,p)%p
        g=(g+(1 if pow(i,18,37)==1 else -1)*y)%p
    assert g*g%p==37
    b=(5+g)*pow(5-g,-1,p)*pow((6+g)*pow(6-g,-1,p),21,p)%p
    table={pow(z,i,p):i for i in range(37)}
    return tuple(table[pow(w,(p-1)//37,p)]for w in (a,b))


@cache
def special(p,g):
    h=10+111*g
    D={pow(p,j,333)for j in range(36)}
    assert h not in D and 332 not in D
    assert (260 in D)==(p in (47,149))
    if p in (47,211):
        assert 10 in {v%111 for v in D}
        for i in ((0,)if p==47 else (0,2)):
            d,a,b,t,r,x,y=cyc.RULES[10,i]
            value,_=special_data().residue(p,10,i,0)
            assert value!=1
            assert pow(x,3,r)==(r-1 if i==2 else 1)
            one_triple(r,pow(x,2*g,r)*pow(y,24,r)%r)
    else:
        assert p in (149,223) and 112 in D
        assert kummer(p)[0]
        one_triple(37,10)
        if p==223:
            assert g==0
            v=sym.symbol(p,18,15)
            assert v
            one_triple(19,pow(15,24,19))
    return True
