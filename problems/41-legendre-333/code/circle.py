"""Quadratic characters on the order-333 circle. Verify the profiles,
the saved sign words, and the obstructions to arbitrary partners.
"""
from collections import Counter
from hashlib import sha256
import json
from itertools import product
from math import comb, gcd, prod
from pathlib import Path

from four_swaps import symbol, valuation
from graphs import census
from lift import check, project
from separation import primality

if not __debug__:
    raise SystemExit("Run without -O or PYTHONOPTIMIZE.")

E=Path(__file__).resolve().parents[1]/'evidence'
DIGEST='7f5fc0324dab87f37645c19263d3c2a5acf2e68ebaec0bf3b0c1df0a57696c6a'


def read():
    raw=(E/'circle.json').read_bytes()
    assert sha256(raw).hexdigest()==DIGEST
    return json.loads(raw)


# Base 11 in the basis 1,t,t^2 with t^3=-t-4. The pair (u,v) means u+i v.
def rep(a):return a%11,a//11%11,a//121
def pack(a,b,c):return a%11+11*(b%11)+121*(c%11)
def plus(x,y):return pack(*(a+b for a,b in zip(rep(x),rep(y))))
def minus(x,y):return pack(*(a-b for a,b in zip(rep(x),rep(y))))
def scale(x,a):return pack(*(a*b for b in rep(x)))
def mul(x,y):
    a,b,c=rep(x);d,e,f=rep(y)
    q=b*f+c*e;r=c*f
    return pack(a*d-4*q,a*e+b*d-q-4*r,a*f+b*e+c*d-r)
def times(s,t):
    u,v=s;x,y=t
    return minus(mul(u,x),mul(v,y)),plus(mul(u,y),mul(v,x))
def pow0(a,k):
    ret=(1,0)
    while k:
        if k%2:ret=times(ret,a)
        a=times(a,a)
        k//=2
    return ret
def norm(i):return min(i,121*i%333,121*121*i%333)
def points():
    assert all((x*x*x+x+4)%11 for x in range(11))
    g=(665,694);r=[(1,0)]
    for k in range(332):r.append(times(g,r[-1]))
    assert len(set(r))==333 and all(plus(mul(a,a),mul(b,b))==1 for a,b in r)
    assert [k for k,(u,v)in enumerate(r)if u<11 and v<11]==[0,111,222]
    return r
def orbit():
    out=sorted({norm(i)for i in range(333)if i%111})
    assert len(out)==110
    return out
def features():
    r=points();I=orbit()
    sq={mul(i,i)for i in range(1,1331)}
    assert len(sq)==665
    def value(a,b,c):
        bits=[]
        for k in I:
            u,v=r[k];z=plus(plus(scale(u,a),scale(v,b)),c)
            assert z
            bits.append(int(z not in sq))
        return tuple(x^bits[0] for x in bits)
    src=[(1,a,b)for a in range(11)for b in range(11)]+[(0,1,c)for c in range(11)]
    cols=[value(*row)for row in src]
    assert len(cols)==132
    cols=list(dict.fromkeys(x for x in cols if any(x)))
    assert len(cols)==120
    acts=[]
    for e,l in product((1,-1),range(3)):
        ix=[I.index(norm((e*k+111*l)%333))for k in I]
        q=[]
        for col in cols:
            v=tuple(col[i]^col[ix[0]] for i in ix)
            q.append(cols.index(v))
        assert sorted(q)==list(range(len(cols)))
        acts.append(q)
    return cols,acts


def power(x):
    v=3*sum(t*t for t in x)-sum(x)**2
    assert v%8==0
    return v//8


def triples(s):
    for a,b in product(range(-21,22,2),repeat=2):
        c=s-a-b
        if abs(c)<=21:
            yield (a,b,c)


def profiles():
    valid={16,43,124,151}
    for s in (-5,13):
        qs={167-power(x) for x in triples(s) if prod(x)%3 and 0<power(x)<167}
        assert qs=={16,34,43,70,88,106,115,124,142,151,160}
        for q in qs:
            pp=[p for p in range(2,q+1) if q%p==0 and all(p%i for i in range(2,p))]
            bad=any(p%3==2 and valuation(q,p)%2 for p in pp)
            assert bad==(q not in valid)
            if not bad:
                assert all(4 in {pow(p,i,9) for i in range(6)} for p in pp)
        hist=Counter()
        for v in triples(s):
            if power(v) in valid:
                assert sorted(x%6 for x in v)==[1,1,5]
                hist[power(v)]+=1
        assert hist=={16:3,43:6,124:6,151:6}
    words=set()
    for d,e in [(1,1),(-5,1),(-1,3),(-3,5)]:
        for a,b,c in triples(1-3*(d+e)):
            if power((a,b,c)) in valid:
                for u,v in ((d,e),(e,d)):
                    words.add((a,u,v,b,u,v,c,u,v))
    graph=set()
    for pair in census():
        for x in pair:
            for s,e in product(range(9),(1,-1)):
                z=tuple(x[(s+e*i)%9]for i in range(9))
                if z[1]==z[4]==z[7] and z[2]==z[5]==z[8] and all(z[t]%3 for t in (0,3,6)):
                    graph.add(z)
    assert words==graph and len(words)==147
    table=set()
    for z in words:
        sign=[(z[j]%6==5)for j in (0,3,6)]
        assert sum(sign)==1
        p=[(37-z[j]-2*sign[j//3])//6 for j in (0,3,6)]
        q=tuple([*p,(37-z[1])//2,(37-z[2])//2,sign.index(True)])
        assert sum(q[:5])==55
        table.add(q)
    assert len(table)==len(words)
    return words,sorted(table)


def source(cols,acts,tab):
    lines=[(E/'cosines.txt').read_text().strip(),' '.join(map(str,orbit()))]
    lines+=[str(len(cols))]+[''.join(map(str,r))for r in cols]
    lines+=[' '.join(map(str,r))for r in acts]
    lines+=[str(len(tab))]+[' '.join(map(str,v))for v in tab]
    return ('\n'.join(lines)+'\n').encode()


def corr(x):
    return [sum(a*b for a,b in zip(x,x[i:]+x[:i])) for i in range(len(x))]


def signature(x):
    c=corr(x)
    return min(tuple(c[i*r%333]for i in range(1,167))for r in range(1,333)if gcd(r,333)==1)


def retained(book,cols,acts,words):
    results=book['search']
    assert len(results)==117
    rows={}
    total=[0]*10
    for i,part in enumerate(results):
        *records,tail=part.splitlines()
        op,j,*nums=tail.split()
        assert op=='done' and int(j)==i and len(nums)==10
        assert int(nums[0])==comb(119-i,3) and len(records)==int(nums[-1])
        total=[a+int(b) for a,b in zip(total,nums)]
        for w in records:
            tag,word,*code=w.split()
            a,b,c,d,m,n=map(int,code)
            assert tag=='word' and a==i<b<c<d<120 and 0<=m<65536 and 0<=n<3
            ix=[a,b,c,d]
            assert all(ix<=sorted(t[k]for k in ix)for t in acts)
            data={}
            for j,v in enumerate(orbit()):
                t=sum(cols[h][j]<<k for k,h in enumerate(ix))
                data[v]=-1 if m>>t&1 else 1
            x=tuple(data[norm(i)]if i%111 else (1 if i//111!=n else -1)for i in range(333))
            assert word==''.join('+'if v==1 else '-'for v in x)
            assert sum(x)==1 and all(x[i]==x[121*i%333]for i in range(333))
            assert tuple(project(x,9)) in words
            rows[word]=x
    assert total==[8214570,1371180,44654730240,1201173578,291500580,227164073,
                   56986794,4135548,74290,44]
    assert len(rows)==29
    expected={signature(x)for x in rows.values()}
    assert len(expected)==len(book['cases'])==23
    assert {signature(rows[v['row']])for v in book['cases']}==expected
    return rows


def realnorm(row,n):
    # Work in the cyclic ring until the final product. Then clear the
    # last coefficient in the 37-coordinate and use the short relation
    # 1+w+w^2=0 in each triple in the other coordinate.
    c=corr(project([int(x<0) for x in row],n))
    t=[167*(i==0)-v for i,v in enumerate(c)]
    assert all(t[j]==t[-j]==t[j*121%n] for j in range(n))
    y=[1]+[0]*(n-1)
    for r in range(1,n):
        if gcd(r,n)!=1 or r!=min(h*r%n for h in (1,-1,121,-121,121**2,-121**2)):
            continue
        b=[t[j*r%n]for j in range(n)]
        y=[sum(x*z for x,z in zip(y,b[k::-1]+b[:k:-1]))for k in range(n)]
    l=n//37
    # 37 is one modulo 9, and 297 is one modulo 37 and zero modulo 9.
    u=[v-y[(37*i+297*36)%n]for i,v in enumerate(y)]
    if l>1:
        u=[v-u[(37*(i%(l//3)+2*(l//3))+297*i)%n]for i,v in enumerate(u)]
    assert not any(u[1:]) and u[0]>0
    return u[0]


def terminal(case,prove,row):
    f,g=case['factor']
    assert f==[[1102187497,1]] and f[0][0]%37==10
    assert g==[[11,2],[6337,1],[86137,1],[39647494363,1]]
    for n,fac in [(37,f),(111,g)]:
        for p,e in fac:
            prove(p)
            assert gcd(p,n)==1
            if p==86137:
                assert n==111 and p%111==1 and e==1
                r=next(r for j in range(2,p)if (r:=pow(j,(p-1)//37,p))!=1)
                assert symbol(p,r)==27
                assert all(symbol(p,pow(r,i,p))==27*i%37 for i in (1,10,26,-1,-10,-26))
                assert [k for k in product((1,-1),repeat=3)
                        if (k[0]+10*k[1]+26*k[2])%37==0]==[(1,1,1),(-1,-1,-1)]
            else:
                assert 10 in {pow(p,k,n)for k in range(36)}
        assert realnorm(row,n)==prod(p**e for p,e in fac)
    assert project(row,9)==[-7]+[1]*8
    assert sum(v*v for v in project(row,111))==367
    y,z=case['margins']
    assert z==y[:1]+y[:0:-1] and y!=z
    for w in (y,z):
        check(project(row,37),w)
        assert w[0]==-5 and len({a%3 for a in w})>1
        assert all(w[i]==w[i*10%37] for i in range(37))
    assert case['test']==''.join(f'tested {i} 7 6 7 729 177147 98565 5082 1039 0 0\n'for i in (0,1))


def verify():
    book=read()
    words,table=profiles()
    cols,acts=features()
    assert sha256(source(cols,acts,table)).hexdigest()==book['source']
    rows=retained(book,cols,acts,words)
    hist=Counter()
    prove=primality(book['lucas'])
    for case in book['cases']:
        row=rows[case['row']]
        if 'factor' in case:
            terminal(case,prove,row)
            continue
        n,p=case['order'],case['prime']
        assert n in (37,111,333) and gcd(p,n)==1
        hist[n]+=1
        prove(p)
        a=realnorm(row,n)
        assert a==case['norm'] and a%p==0
        h={j%n for j in (1,-1,121,-121,121**2,-121**2)}
        assert len(h)==6 and n-1 in {pow(p,k,n)for k in range(36)}
        f=next(i for i in range(1,37)if pow(p,i,n)in h)
        assert valuation(a,p)%(2*f)!=0
    assert hist=={37:16,111:5,333:1}
    print("circle: 147 profiles, 44 hits, 29 signs, 23 targets, 22 norm obstructions and one projection")


def partner_input(a,ys,totals):
    enc=''.join(str((v+3)//2)for v in a)
    return ''.join(' '.join(map(str,(j,enc,*[y[pow(2,i,37)] for i in range(12)],
                                      y[0],len(totals),*sum(totals,()))))+'\n'
                   for j,y in enumerate(ys)).encode()


def partner(cache):
    prog=cache.compile('circle_partner')
    def center(w):
        s=sum(i*x for i,x in enumerate(w))%333
        return project(w[s:]+w[:s],111)
    ab=[center(w)for w in json.loads((E/'witnesses'/'id4.json').read_text())]
    for k,(a,b) in enumerate((ab,ab[::-1])):
        t=tuple(project(b,3))
        assert t[0] in (-5,13)
        inp=cache.folder/f'circle-control-{k}.in'
        inp.write_bytes(partner_input(a,[project(b,37)],[t]))
        out=cache.job(f'circle-control-{k}',[prog],stdin=inp).read_text().splitlines()
        got=[]
        for s in out:
            if s.startswith('pair '):
                u=[2*int(x)-3 for x in s.split()[2]]
                check(a,u)
                got.append(u)
        assert b in got
    case=next(c for c in read()['cases']if 'factor'in c)
    a=project([1 if k=='+'else -1 for k in case['row']],111)
    inp=cache.folder/'circle-test.in'
    inp.write_bytes(partner_input(a,case['margins'],[(13,-15,3),(13,3,-15)]))
    cache.job('circle-test',[prog],stdin=inp,out=case['test'].encode())


def replay(cache):
    partner(cache)
    book=read()
    inp=cache.folder/'circle.in'
    inp.write_bytes(source(*features(),profiles()[1]))
    assert sha256(inp.read_bytes()).hexdigest()==book['source']
    for k,out in enumerate(book['search']):
        cache.job(f'circle-{k}',[cache.compile('circle'),k,k+1],stdin=inp,out=out.encode())


if __name__=='__main__':
    verify()
