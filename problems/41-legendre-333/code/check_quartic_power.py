"""Alternate verification of quartic powers by trace bounds, Teichmueller lifts
and a separate search on independent slots. The parameter list and the character table are shared with the first check."""
import json
from pathlib import Path
from collections import Counter
from functools import cache
from math import prod,isqrt,gcd
from hashlib import sha256
from quartic_power import cases
from cubic_symbols import RULES as table

if not __debug__:
    raise SystemExit('Run with assertions enabled.')

D=Path(__file__).resolve().parents[1]
raw=(D/'evidence/quartic-power.json').read_bytes()
assert sha256(raw).hexdigest()=='3f0b50049af50a0a03e04cf9d32f69a44c21c4e6a2b0fd3bf818af64ce201d99'
A=json.loads(raw)
C=cases()
assert len(C)==len(A['rows'])==3854
F={int(k):v for k,v in A['polys'].items()}
J={tuple(k):v for k,v in A['integers']}
assert len(F)==645 and len(J)==1369
U=[x for x in reversed(range(333))if gcd(x,333)==1]

@cache

def gp(*vs):
    more=[1];out={1}
    while more:
        z=more.pop()
        for y in vs:
            u=z*y%333
            if u not in out:out.add(u);more.append(u)
    return frozenset(out)
L={next(h for h in U if h%9==2**i%9 and h%37==2**j%37):(i,j)
   for i in range(6)for j in range(36)}
assert len(L)==216
G=gp(112,46)
H=gp(112,46,-1)
assert len(G)==27 and len(H)==54
R=tuple(next(h for h in U if (2*L[h][0]+L[h][1])%4==k)for k in range(4))

def orbit(h,D):return {h*d%333 for d in D}

@cache

def prime(n):return n>1 and all(n%z for z in range(2,isqrt(n)+1))

@cache

def factor(n):
    k=2;out={}
    while n>1:
        if k*k>n:k=n
        if n%k==0:
            out[k]=0
            while n%k==0:n//=k;out[k]+=1
        k=3 if k==2 else k+2
    return out

@cache

def roots(p):
    a=F[p];d=len(a)
    assert prime(p) and d==len(gp(p))
    q=p**10
    one=[1]+[0]*(d-1)
    x=[0]+one[:-1]if d>1 else [(-a[0])%q]
    def mul(u,v):
        w=[0]*(2*d-1)
        for i,t in enumerate(u):
            if t:
                for j,b in enumerate(v):w[i+j]+=t*b
        for k in range(2*d-2,d-1,-1):
            c=w[k]%q
            for j,y in enumerate(a):w[k-j-1]-=c*y
        return [y%q for y in w[:d]]
    r=p**9*pow(p**9,-1,333)
    y=one
    for bit in bin(r)[2:]:
        y=mul(y,y)
        if bit=='1':y=mul(y,x)
    assert all((t-u)%p==0 for t,u in zip(x,y))
    tab=[one]
    for _ in range(333):tab.append(mul(tab[-1],y))
    assert tab.pop()==one
    for k in (9,111):assert all(sum(v)%q==0 for v in zip(*tab[::k]))
    return tab

def val(p,terms,g):
    tab=roots(p);v=[0]*len(F[p])
    for i,b in terms:
        for j,z in enumerate(tab[i*g%333]):v[j]+=z*b
    e=0
    while e<10 and all(t%(p**(e+1))==0 for t in v):e+=1
    return e

@cache

def label(key):
    d,a,b,t=key
    m={u:(a*i+b*j)%d for u,(i,j)in L.items()}
    parts=tuple(tuple(u for u in U if m[u]==j)for j in range(d))
    assert all(len(c)*d==216 for c in parts)and m[332]==d//2
    q=[sum(1 for h in c if h*(1+t)//333==h*t//333)for c in parts]
    w=[v-min(q)for v in q]
    assert all(w[j]+w[j-d//2]==max(w)for j in range(d))
    return m,parts,w

@cache

def basis(key):
    m,P,w=label(key)
    ker=P[0]
    r=sum(a%37==1 for a in ker)
    digits={1:[[i]for i in range(6)],2:[[0],[8,1],[7,2]],3:[[0],[3]],6:[[0]]}[r]
    out=[]
    for j in range(36*r//len(ker)):
        for v in digits:
            terms=tuple(sorted({h*(9*(2**j)+37*x)%333 for h in ker for x in v}))
            assert len(terms)*r==len(ker)*len(v)
            out.append(terms)
    assert len(out)==len(w)
    return out

def trace(k):return {333:0,111:3,37:-6,9:0,3:-108,1:216}[333//gcd(333,k)]

@cache

def gram(key):
    return [[sum(trace(a-b)for a in x for b in y)for y in basis(key)]for x in basis(key)]

@cache

def cert(p,key):
    m,P,w=label(key)
    v=J[p,*key]
    assert m[p%333]==0 and len(v)==len(w)
    terms=[(h,n)for n,B in zip(v,basis(key))if n for h in B]
    assert sum(a*sum(b*t for b,t in zip(v,row))for a,row in zip(v,gram(key)))==216*p**max(w)
    for c,t in zip(P,w):
        if t:assert val(p,terms,c[0])>=t
    return terms

@cache

def aux(r,s):
    a=1
    for _ in range(s+1):
        a+=666*r
        while not prime(a):a+=666*r
    k=2
    while True:
        root=pow(k,(a-1)//333,a)
        if len({pow(root,i,a)for i in range(333)})==333:break
        k+=1
    return a,[pow(root,t,a)for t in range(333)]

@cache

def char(t,k):
    d,a,b,h,r,x,y=table[t,k]
    key=(d,a,b,h)
    m,P,w=label(key)
    assert prime(r) and r>3 and d in (6,12,18,36)
    if r==5:
        assert k in (20,21)
        z=[(1,0)]
        for j in range(1,d):
            u,v=z[-1];z.append((-3*v%5,3*(u-v)%5))
        assert z[-1][1]*-3%r==1 and (z[-1][0]-z[-1][1])%r==0
    else:
        assert pow(x,6,r)==pow(y,36,r)==1
        z=[]
        for c in P:
            val,={pow(x,L[u][0],r)*pow(y,L[u][1],r)%r for u in c}
            z.append((val,0))
    assert len(set(z))==d and z[d//2]==(r-1,0)
    assert all(sum(v[j]*b for v,b in zip(z,w))%r==0 for j in (0,1))
    assert any(m[g]for g in U if g%9==1)
    return key,r,z

@cache

def residue(p,t,k,s):
    key,r,z=char(t,k)
    terms=cert(p,key)
    mod,coeff=aux(r,s)
    assert p!=mod
    xx=yy=1
    for (a,b),c in zip(z,label(key)[1]):
        q=sum(u*coeff[i*c[0]%333]for i,u in terms)%mod
        assert q
        xx=xx*pow(q,a,mod)%mod
        yy=yy*pow(q,b,mod)%mod
    return pow(xx,(mod-1)//r,mod),pow(yy,(mod-1)//r,mod)


def equation(p,X,t,k,s):
    key,r,z=char(t,k)
    m=label(key)[0]
    if m[p%333]:return 1
    a,b=residue(p,t,k,s)
    q=aux(r,s)[0]
    # Sum independently over all members of the coset, including Frobenius.
    i,j=map(sum,zip(*(z[m[h]]for h in X)))
    if k==21:return pow(a,j,q)*pow(b,i-j,q)%q
    return pow(a,i,q)*pow(b,-j,q)%q

def count(lim,cols,mod):
    # Assign all three numbers separately. The expected count is reached
    # iff the equations force each triple to be constant.
    size=[1,1];lists=[[],[]]
    for n,c in sorted(zip(lim,cols),reverse=True):
        i=int(size[0]>size[1])
        size[i]*=n+1;lists[i].append((n,c))
    def build(entries,inv):
        b=Counter({(1,)*len(mod):1})
        for n,c in entries:
            z=Counter()
            for j in range(n+1):
                g=[pow(x,-j if inv else j,q)for x,q in zip(c,mod)]
                for v,ways in b.items():
                    z[tuple(x*y%q for x,y,q in zip(g,v,mod))]+=ways
            b=z
        return b
    u=build(lists[0],False)
    v=build(lists[1],True)
    return sum(z*v[s]for s,z in u.items())

@cache

def valuations(M,L0,a,y,v,p,e):
    s=(L0-M)//9
    x=(s+a+2*y)//4;u=(s-a+2*v)//4
    assert 4*x==s+a+2*y and 4*u==s-a+2*v
    V=((x,y),(u,v),(x-y,-y),(u-v,-v))
    terms=[(0,M)]
    for j in range(36):
        for t,d in enumerate(V[j%4]):terms.append((9*pow(2,j,37)+t*111,d))
    z={};total=0
    for h in R:
        d=val(p,terms,h)
        assert d<10
        total+=d
        for x in orbit(h,H):z[x]=d
    assert total==e and len(z)==216
    return z

seen=Counter()

def run_test(par,l,tests,third=False):
    M,L0,a,y,v,q=par
    u=10 if l==10 else 46 if l==112 else 112
    assert u in G
    mod=[]
    for t,k,s in tests:
        key,r,z=char(t,k)
        m=label(key)[0]
        assert m[u]!=0 and (m[u]*3)%key[0]==0
        if l!=10:assert not m[10] and not m[l]
        b=aux(r,s)[0]
        assert q%b
        mod.append(b)
    lim=[];cols=[];forced=1
    for p,e in factor(q).items():
        if p==3:continue
        if p==37:
            assert (L0,M%9)==(148,4)
            continue
        Dp=gp(p)
        if 332 in Dp:continue
        D0=gp(p,10)if l!=10 else Dp
        E=gp(*D0,l)if l!=10 else Dp
        if u in E:
            for t,k,s in tests:assert label(char(t,k)[0])[0][p%333]
            continue
        assert 332 not in E
        V=valuations(M,L0,a,y,v,p,e)
        todo={h for h in U if V[h]}
        while todo:
            h=max(todo)
            n=V[h]
            index=len(E)//len(D0)
            c=index if third else 1
            n=n*index//c
            forced*=n+1
            for j in [2,1,0]:
                b=h*pow(u,j,333)%333
                full=orbit(b,E)|orbit(-b,E)
                assert full<=todo and all(V[x]==V[h]for x in full)
                todo.difference_update(full)
                X=orbit(b,D0)
                lim.append(n)
                cols.append(tuple(pow(equation(p,X,*z),c,r)for z,r in zip(tests,mod)))
            assert all(prod(v)%r==1 for v,r in zip(zip(*cols[-3:]),mod))
    assert len(lim)%3==0
    actual=count(lim,cols,mod)
    assert actual==forced,(par,l,tests,actual,forced)
    seen['all']+=1
    seen['nonempty']+=bool(lim)
    seen['slots']+=len(lim)
    seen['assignments']+=prod(n+1 for n in lim)
    seen['forced']+=forced
    seen['third']+=third

def run():
    seen.clear()
    dirs={112,46,16,7}
    assert len({gp(i,10)for i in dirs})==4
    for i,((s,d),case)in enumerate(zip(A['rows'],C)):
        M,l,h,t,a,y,v,q,r,gg,kk=case
        if s:M,l,h,t,a,y,v,q,gg=167-M,167-l,-h,668-t,-a,-y,-v,r,kk
        if d[0]in ('ray','group'):continue
        par=M,l,a,y,v,q
        try:
            run_test(par,10,d[1])
            if d[0]=='short':continue
            good=set()
            for k,tests in d[2].items():
                assert int(k)in dirs
                run_test(par,int(k),tests);good.add(int(k))
            if d[0]=='scaled':
                assert len(good)==2
                run_test(par,d[3],d[4],True);good.add(d[3])
            else:assert d[0]=='lines'
            assert len(good)==3 and good<=dirs
        except Exception:
            print('failure',i,par,d,flush=True);raise
    for p in F:roots(p)
    for p,*key in J:cert(p,tuple(key))
    assert seen==dict(assignments=2686433809,forced=30253,slots=14964,
                     all=10007,nonempty=3555,third=25)
    print('Independent quartic tests',dict(seen))
if __name__=='__main__':run()
