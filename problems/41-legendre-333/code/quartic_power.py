"""Data and exact tests for the unique real quartic subfield at order 333.

The evidence gives a disjunction for each pair: choose either side for
which a contradiction can be proved. A row or a multiplier of the
original binary problem is never selected by the evidence.
"""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product
import json
from math import gcd,isqrt,prod
from pathlib import Path
from typing import NamedTuple

from cubic_arithmetic import (U,J,valid9,small,decomposition,square,letters,
                              mass,mod3,cubic)
from cubic_symbols import (Symbols,RULES,quotient,character,auxiliary,
                           period,subgroup,distribution)
from quad_field import ray_possible

if not __debug__:
    raise SystemExit('Run with assertions enabled.')

EVIDENCE=Path(__file__).resolve().parents[1]/'evidence'
BOOK='3f0b50049af50a0a03e04cf9d32f69a44c21c4e6a2b0fd3bf818af64ce201d99'
U4={u:(2*i+j)%4 for u,(i,j)in U.items()}
SQ={i*i%37 for i in range(1,37)}
DIR=(112,46,16,7)
REPS=tuple(next(u for u in U if U4[u]==j)for j in range(4))
H=frozenset(k for k in U if U4[k]==0)
P=frozenset(k for k in H if k%3==1)
assert len(H)==54 and len(P)==27 and H==P.union(333-k for k in P)
assert pow(46,3,333) in (10,100)
assert Counter((J[k]+J[(1-k)%37])%4 for k in range(2,37))==dict(enumerate((8,12,9,6)))
BOUND=167**4
PRIMES=tuple(v for v in range(2,isqrt(BOUND)+1) if all(v%j for j in range(2,isqrt(v)+1)))


@cache
def factors(n):
    assert 0<n<=BOUND
    r=[]
    for p in PRIMES:
        if p*p>n:break
        if n%p:continue
        f=0
        while n%p==0:
            f+=1
            n//=p
        r.append((p,f))
    if n!=1:r.append((n,1))
    return tuple(r)


@cache
def fixed(q):
    G=H
    for p,e in factors(q):
        d=decomposition(p,333)
        if p==3:
            if e%2:return
            continue
        if p!=37 and 332 in d:
            i,j=U[p%333];f=4//gcd(2*i+j,4)
            if e%(2*f):return
        else:G=G&d
    return G


def enlarge(G,z):
    return frozenset(k*pow(z,i,333)%333 for k in G for i in range(9))


@cache
def test(M,L,h,G):
    assert G<=H
    if 112 in G:return False
    d=len({u%37 for u in G})
    e=sum(u%9==1 for u in G)
    if M%d>3 or 3<L<(e-1)**2:return False
    if h and any(u%9 not in (1,8)for u in G):return False
    if 332 in G and not square(cubic(L,(37*h,0))):return False
    return True


@cache
def feasible(M,L,h,G):
    if not test(M,L,h,G):return False
    d=len({u%37 for u in G})
    e=sum(u%9==1 for u in G)
    for w in small(37,L,(37*h,0)):
        if e==1:return True
        for c in product(*(letters(z,e)for z in w)):
            if not (M-mass(c))%d and mod3(c)==1:return True
    return False


def choices():
    for M in range(56,87):
        for L in range(1,167):
            s,r=divmod(L-M,9)
            t=4*M-s
            if r or t>334:continue
            for h in (0,1,-1):
                if not valid9(L,(37*h,0)):continue
                yield M,L,h,s,t


@cache
def amps(s):
    options=[]
    for y in range(1,23):
        for v in range(23):
            l=222*(y*y+v*v)
            if l>=334**2:continue
            b=6*(y*y-v*v-12*y*v)
            for a in range(-54,55):
                if (s+a+2*y)%4 or (s-a+2*v)%4:continue
                options.append((a,y,v,l,b))
    return options


def pos(t,a,l,b):
    if t*t<=37*a*a:return 0
    x=t*t+37*a*a-l
    if x<=0:return 0
    n=x*x-37*(2*t*a-b)**2
    if n<=0:return 0
    assert n%256==0,(t,a,l,b,n)
    return n//256


@cache
def cases():
    stats=Counter()
    out=[]
    base=list(choices())
    assert len(base)==75
    for M,L,h,s,t in base:
        for a,y,v,l,b in amps(s%4):
            q=pos(t,a,l,b)
            if not q:continue
            r=pos(668-t,-a,l,b)
            if not r:continue
            stats['all']+=1
            G=fixed(q)
            K=fixed(r)
            if not G or not K:continue
            stats['valuations']+=1
            if len(G&K)>3:continue
            stats['intersection']+=1
            if not test(M,L,h,G)or not test(167-M,167-L,-h,K):continue
            stats['bounds']+=1
            if not feasible(M,L,h,G)or not feasible(167-M,167-L,-h,K):continue
            stats['triples']+=1
            out.append((M,L,h,t,a,y,v,q,r,G,K))
    assert stats==dict(all=71133,valuations=8396,intersection=8021,bounds=4254,triples=3854)
    return out


def order4(p):
    return 4//gcd(U4[p%333],4)


def direction(g):
    assert g in P
    if g in (1,10,100):return None
    t,=[d for d in DIR if g in enlarge({1,10,100},d)]
    return t


def line(t,k):
    d,a,b,u,*_=RULES[t,k]
    if t==10:return 10
    h,=[h for h in DIR if not quotient(d,a,b,u)[0][h]]
    return h


class Row(NamedTuple):
    M:int
    L:int
    h:int
    t:int
    a:int
    y:int
    v:int
    q:int
    G:frozenset

    def layers(self):
        s=(self.L-self.M)//9
        x,b=divmod(s+self.a+2*self.y,4)
        u,c=divmod(s-self.a+2*self.v,4)
        assert b==c==0
        return ((x,self.y),(u,self.v),(x-self.y,-self.y),(u-self.v,-self.v))

    def ray(self):
        good=all(p==3 or p%9 in (2,4,5,7) or p%9==8 and p%37 in SQ
                 for p,_ in factors(self.q))
        return (self.h and self.L%37 and good and
                not any(map(ray_possible,small(37,self.L,(37*self.h,0)))))

    def free(self):
        return [(p,e)for p,e in factors(self.q)
                if p not in (3,37)and 332 not in decomposition(p,333)]

    def support(self,l):
        if l==10:
            return [(p,e)for p,e in self.free()if 10 not in subgroup(p,10)]
        assert l in DIR
        return [(p,e)for p,e in self.free()
                if direction(pow(p,order4(p),333))in (None,l)]


def side(i,s):
    M,L,h,t,a,y,v,q,r,A,B=cases()[i]
    assert s in (0,1)
    if s:return Row(167-M,167-L,-h,668-t,-a,-y,-v,r,B)
    return Row(M,L,h,t,a,y,v,q,A)


class Tests(Symbols):
    @cache
    def labels(self,row,p,e):
        assert p not in (3,37)
        mat=self.roots(p)
        V=row.layers()
        tab=[(0,row.M)]
        for j in range(36):
            x,y=V[j%4]
            k=9*pow(2,j,37)
            tab.append((k,x))
            tab.append((k+111,y))
        out=[]
        for h in REPS:
            v=[sum(y*mat[x*h%333][j]for x,y in tab)for j in range(period(p))]
            n=next(a for a in range(10)if any(x%p**(a+1)for x in v))
            out.append(n)
        assert sum(out)==e and all(out[U4[h*p%333]]==out[U4[h]]for h in REPS)
        return out

    def blocks(self,row,l):
        # l=10 uses single valuations. Each other test uses sums on
        # lines. Each triple is accompanied by its conjugate triple.
        out=[]
        action=10 if l==10 else (46 if l==112 else 112)
        for p,e in row.support(l):
            vals=self.labels(row,p,e)
            D=subgroup(p,action)
            E=D if l==10 else enlarge(D,l)
            assert 332 not in E and action not in E
            n=len(E)//len(D)
            assert n in (1,3)
            done=set()
            for h in U:
                v=vals[U4[h]]
                if not v or h in done:continue
                out.append((p,h,v*n))
                for s in (h,h*action,h*action**2):
                    for k in E:
                        for g in (s*k%333,-s*k%333):
                            assert g not in done and vals[U4[g]]==v
                            done.add(g)
            assert len(done)==54*sum(x>0 for x in vals)
        return out

    def equation(self,row,l,parts,test):
        u,k,s=test
        d,a,b,t,r,*_=RULES[u,k]
        assert u in (10,112,46) and s>=0 and line(u,k)==l
        character(u,k)
        mod=auxiliary(r,s)[0]
        assert row.q%mod
        action=10 if l==10 else (46 if l==112 else 112)
        labels=quotient(d,a,b,t)[0]
        assert any(labels[g]for g in decomposition(37,333))
        assert labels[action] in (d//3,2*d//3)
        for p,_ in row.free():
            if not labels[p%333] and (p not in {x for x,h,n in parts}):
                assert l==10 and 10 in subgroup(p,10)
        columns=[]
        for p,h,n in parts:
            col=tuple(self.entry(p,h*x%333,u,k,s)for x in (1,action,action**2))
            assert prod(col)%mod==1
            columns.append(col)
        return mod,columns

    def equal(self,row,l,tests,scaled=False):
        parts=self.blocks(row,l)
        eqs=[self.equation(row,l,parts,t)for t in tests]
        if scaled:
            assert l in DIR
            new=[]
            for i,(p,h,n)in enumerate(parts):
                # For the last of three line tests the difference of
                # two ordinary line sums is divisible by three.
                if l not in subgroup(p,112):
                    assert n%3==0
                    n//=3
                    for mod,cols in eqs:cols[i]=tuple(pow(x,3,mod)for x in cols[i])
                new.append((p,h,n))
            parts=new
        expected,actual,extra=distribution(parts,eqs)
        assert expected==actual and not extra

    def check(self,i,s,data):
        row=side(i,s)
        name=data[0]
        if name=='group':
            assert any(u in row.G for u in (46,16,7))
            return
        if name=='ray':
            assert row.ray()
            return
        self.equal(row,10,data[1])
        if row.q%37==0:
            assert (row.L,row.h,row.M%9)==(148,0,4)
        if name=='short':
            assert not feasible(row.M,row.L,row.h,enlarge(row.G,10))
            return
        assert name in ('lines','scaled')
        lines={int(k):v for k,v in data[2].items()}
        assert set(lines)<=set(DIR)
        if 112 in lines:
            assert not lines[112] and not row.support(112)
        for l,tests in lines.items():self.equal(row,l,tests)
        if name=='lines':
            assert len(lines)==3
        else:
            assert len(lines)==2 and data[3] in DIR and data[3] not in lines
            self.equal(row,data[3],data[4],True)


def verify():
    raw=(EVIDENCE/'quartic-power.json').read_bytes()
    assert sha256(raw).hexdigest()==BOOK
    data=json.loads(raw)
    rules=Tests(data)
    assert len(data['rows'])==len(cases())
    for i,(s,t)in enumerate(data['rows']):
        rules.check(i,s,t)
    result=Counter(t[0]for s,t in data['rows'])
    print('Quartic powers',len(cases()),dict(result),len(rules.polys),len(rules.ints))


if __name__=='__main__':
    verify()
