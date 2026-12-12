"""A reflection in one projected word and an order-three action in the other.

The proof uses only the generators in reflection.json. No search for
short vectors or conjectural class group data enters this verification.
"""
from collections import Counter,defaultdict
from functools import cache
from hashlib import sha256
from itertools import product
from math import isqrt,prod
import json

from classified import decode,proj37
from four import determinant
from lift import project,demand
from mixed import DIR,cyc,ev,order
from six37 import C,records,Z as CLASS
import quadratic


EVIDENCE=json.loads((DIR/'reflection.json').read_text())
SHORT={int(p):data for p,data in EVIDENCE['small'].items()}
TRIPLES=[[-1,-1,3],[-11,-5,17],[-5,3,3],[-15,3,13],[-5,1,5],[-13,-1,15],
         [-5,-1,7],[-15,5,11],[-5,-3,9],[-9,-5,15],[-5,-5,11],[-13,5,9],
         [-7,-3,11],[-13,7,7],[-9,-1,11],[-11,1,11],[-9,-1,11],[-7,-5,13]]
TASKS=[k for k in range(18)if k!=16]
COLS={k:[t for t in product((-3,-1,1,3),repeat=3)if sum(t)==k]for k in range(-9,10,2)}


def unpinned(p):
    return p!=37 and ((p%3==1 and p%37 in (1,36)) or order(p)==4)


def polynomial(b):
    # Compute the mixed target from the two differences of columns,
    # independently of the correlation key used by reflection.cpp.
    v=decode(b)
    mat=[[v[(37*i+75*j)%111] for i in range(3)]for j in range(37)]
    x=[(a-c)//2 for a,_,c in mat]
    y=[(a-c)//2 for _,a,c in mat]
    u=[]
    for h in range(37):
        demand(not sum(x[i]*y[(i+h)%37]-y[i]*x[(i+h)%37]for i in range(37)))
        u.append(167*(h==0)-sum((x[i]-y[i])*x[(i+h)%37]+y[i]*y[(i+h)%37]
                               for i in range(37)))
    t=[u[1<<i]for i in range(6)]+[u[0]]
    demand(all(t[CLASS[i-1]]==u[i]for i in range(1,37)))
    n=determinant([[sum(u[(i-j)%37]-u[-j]for j in c)for c in C]for i in (1,2,4,8,16,32)])
    return t,n


def places(p,k,t,data):
    if order(p)==4:
        d,add,_,mul,_,_=quadratic.prepare(p)
        demand(d==data[0])
        s=tuple(data[1])
        v=[]
        for _ in range(18):
            v.append(s)
            s=add(mul(s,s),(-2,0))
        demand(s==v[0] and k==2)
        u=[add(add(v[i],v[i+6]),v[i+12]) for i in range(6)]
        out=[]
        for h in range(3):
            a=(t[6]%p,0)
            for i in range(6):a=add(a,mul((t[i],0),u[(i+h)%6]))
            if a==(0,0):out.append((h,1))
        demand(len(out)==1)
        return out
    v=ev(p,k,data[1])
    out=[]
    for h in range(6):
        z=t[6]+sum(t[i]*v[(i+h)%6]for i in range(6))
        e=sum(z%p**i==0 for i in range(1,k+1))
        if e:out.append((h,e))
    demand(sum(e for h,e in out)==k)
    return out


@cache
def groups(p,h,e,a,b):
    q=p*p if order(p)==4 else p
    f=next(i for i in range(1,19)if pow(q,i,19)==1)
    a=a*pow(f,-1,19)
    b=b*pow(f,-1,19)
    logs=[(a*pow(15,j,19),b*pow(17,j,19))for j in (h,h+12,h+24)]
    out=defaultdict(list)
    for ns in product(range(e+1),repeat=3):
        aa,bb=(sum((2*n-e)*v for n,v in zip(ns,r))%19 for r in zip(*logs))
        out[aa,bb].append(ns)
    return out


def signatures(P,choices):
    # Indices h run through reductions of z+1/z at 2^h. At the
    # quadratic bases Frobenius also specifies h+9.
    terms={}
    for (p,h,e),n in zip(P,choices):
        m=[n[(i+2)%3]-n[i]for i in range(3)]
        if not any(m):continue
        v=terms.setdefault(p,[0]*18)
        for i,r in enumerate(m):
            a=(h+12*i)%18
            demand(not v[a])
            v[a]=r
            if order(p)==4:v[(a+9)%18]=(-1 if p%3==2 else 1)*r
    demand(terms)
    return min((tuple((p,tuple(j*v[(i+k)%18]for i in range(18)))
                      for p,v in sorted(terms.items())),k,j)
               for k in range(18)for j in (-1,1))


def tests(t,pp,K):
    P=[(p,h,e)for p,k in Counter(pp).items() if unpinned(p)
       for h,e in places(p,k,t,K[p])]
    boxes=[]
    demand(P)
    for p,h,e in P:
        a,b=K[p][-1] if order(p)==4 else K[p][-2:]
        boxes.append(groups(p,h,e,a,b))
    for u in product(*boxes[:-1]):
        goal=tuple(-sum(i[j]for i in u)%19 for j in (0,1))
        if goal not in boxes[-1]:continue
        for ns in product(*(w[k]for w,k in zip(boxes,u+(goal,)))):
            if any(len(set(v))!=1 for v in ns):
                yield signatures(P,ns)


def check_generator(terms,G):
    # G has no constant coefficient and uses actual exponent order 1..18.
    demand(len(G)==36 and all(type(t) is int for t in G))
    a,b=([0]+v+v[::-1]for v in (G[:18],G[18:]))
    D=prod(p**max(s)for p,s in terms)
    val=[x-y+w for x,y,w in zip(cyc(a,a),cyc(a,b),cyc(b,b))]
    val[0]-=D*D
    demand(len(set(val))==1)
    for p,m in terms:
        demand(order(p) in (1,2) and p%3==1)
        h=max(m)
        demand(h==1 and min(m)==-h)
        # The nontrivial requirements here are modulo p and p^2.
        q=p*p
        _,r,w,*_=SHORT[p]
        w=(w-(w*w+w+1)*pow(2*w+1,-1,q))%q
        demand((w*w+w+1)%q==0)
        # Lift the root of L_37(X)-2 by the square-free
        # factor 1+L_1+...+L_18, L_i(z+z^-1)=z^i+z^-i.
        y,z=2,r
        dy,dz=0,1
        value,slope=1+r,1
        for i in range(2,19):
            dy,dz=dz,(z+r*dz-dy)%q
            y,z=z,(r*z-y)%q
            value+=z
            slope+=dz
        r=(r-value*pow(slope,-1,q))%q
        for i,t in enumerate(m):
            y,z=2,r
            c=[z]
            for j in range(2,19):
                y,z=z,(r*z-y)%q
                c.append(z)
            demand((1+sum(c))%q==0)
            for s in (1,-1):
                u=pow(w,s,q)
                demand(sum((a[j]+u*b[j])*c[j-1]for j in range(1,19))%p**(1+s*t)==0)
            r=(r*r-2)%q
    # The normalization at z=1 determines the root of unity.
    v,w=sum(a)%37,sum(b)%37
    for _ in range(3):
        for t in (-1,1):
            if w==0 and (t*v-D)%37==0:
                demand((sum(a)-D)%37==0 and sum(b)%37==0)
                return D,G
        v,w=-w%37,(v-w)%37
    return None


# Final linear systems in a single prime field.
P=1000333


def root(r):
    demand((P-1)%r==0 and all(P%j for j in range(2,isqrt(P)+1)))
    return next(t for j in range(2,P)if (t:=pow(j,(P-1)//r,P))!=1)


Z,W=root(37),root(3)


def coeff(t):
    x,y,z=t
    return ((x-z)//2+W*((y-z)//2))%P


def pivot_form(G,D,k,direction,sums):
    demand(D%P)
    x=[(a+W*b)%P for a,b in zip(G[:18],G[18:])]
    trace=[]
    for i in range(18):
        z=pow(Z,pow(2,i,37),P)
        trace.append((z+pow(z,-1,P))%P)
    ratio=[]
    for i in range(18):
        z=pow(Z,pow(2,(i-k)%18,37),P)
        v=sum(t*(pow(z,j,P)+pow(z,-j,P))for j,t in enumerate(x,1))
        ratio.append(pow(v*pow(D,-1,P),direction,P))
    # Unknowns are the differences from the central value of the
    # Eisenstein coefficient, represented in F_P via w -> W.
    eq=[[(trace[(i+j+6)%18]-value*trace[(i+j)%18])%P
         for j in range(18)] for i,value in enumerate(ratio)]
    sizes=[len(COLS[v])for v in sums]
    cols=sorted(range(18),key=lambda i:-sizes[i])
    piv=[]
    free=[]
    for i in cols:
        h=len(piv)
        j=next((j for j in range(h,18)if eq[j][i]),None)
        if j is None:
            free.append(i)
            continue
        piv.append(i)
        eq[h],eq[j]=eq[j],eq[h]
        u=pow(eq[h][i],-1,P)
        eq[h]=[t*u%P for t in eq[h]]
        for j in range(18):
            if j!=h and eq[j][i]:
                eq[j]=[(a-eq[j][i]*b)%P for a,b in zip(eq[j],eq[h])]
    demand(len(free)==6)
    rel=[(j,tuple(-eq[i][a]%P for a in free)) for i,j in enumerate(piv)]
    return free,sorted(rel,key=lambda a:(-sum(bool(t)for t in a[1]),sizes[a[0]]))


def last(m,s,G,D,k,direction):
    sums=[2*int(m[i%6])-9 for i in range(18)]
    free,piv=pivot_form(G,D,k,direction,sums)
    j0,p=piv[0]
    tests=hits=0
    def dot(a,b):
        return sum(x*y for x,y in zip(a,b))%P
    for c in COLS[1]:
        if any((x-y)%4 for x,y in zip(c,s)):continue
        positions=[{(coeff(t)-coeff(c))%P for t in COLS[q]} for q in sums]
        demand(all(len(a)==len(COLS[q]) for a,q in zip(positions,sums)))
        lists=[positions[i]for i in free]
        tests+=prod(map(len,lists))
        tab=defaultdict(list)
        for l in product(*lists[:3]):tab[dot(l,p)].append(l)
        for r in product(*lists[3:]):
            d=dot(r,p[3:])
            for u in positions[j0]:
                for l in tab.get((u-d)%P,()):
                    hits+=1
                    demand(any(dot(l+r,t) not in positions[j] for j,t in piv[1:]))
    return tests,hits


def verify():
    gen={tuple((p,tuple(s))for p,s in c):G for c,G in EVIDENCE['gens']}
    demand(len(gen)==len(EVIDENCE['gens'])==12)
    check={x:check_generator(x,v)for x,v in gen.items()}
    demand(sum(v is not None for v in check.values())==2)
    rows=EVIDENCE['targets']
    count=Counter()
    signatures_used=set()
    untested=Counter()
    seen=set()
    totals=Counter()
    for m,b,n,t,pp in rows:
        demand(n==prod(pp) and (t,n)==polynomial(b))
        u=decode(b)
        demand((m,proj37(u))in records())
        triple=project(u,3)
        demand(triple in TRIPLES and b[:18]!=b[18:36])
        cases=list(tests(t,pp,SHORT))
        demand(bool(cases))
        count[len(cases)]+=1
        for x,k,direction in cases:
            signatures_used.add(x)
            if check[x] is None:
                untested['reduction at 37']+=1
                continue
            if (b,x,k,direction)in seen:continue
            seen.add((b,x,k,direction))
            D,G=check[x]
            for i in TASKS+[16]:
                if triple==TRIPLES[i]:
                    a,h=last(m,TRIPLES[i^1],G,D,k,direction)
                    totals[n,'count']+=1
                    totals[n,'first']+=h
                    demand(a==648000)
    demand(count=={6:11,12:1} and signatures_used==set(gen))
    demand(untested['reduction at 37']==60 and len(seen)==12)
    demand(totals[1138626716137,'count']==totals[139898317411,'count']==6)
    print('reflection: 12 generators, 60 assignments fail at 37,',
          '12 final field tests',sorted(totals.items()))


def read(paths):
    demand(set(paths)==set(TASKS))
    candidates=[]
    for i in TASKS:
        p=paths[i]
        digest,totals=EVIDENCE['steps'][str(i)]
        demand(sha256(p.read_bytes()).hexdigest()==digest)
        table=[]
        data=[]
        pending=[]
        for line in p.read_text().splitlines():
            tag,m,b,*r=line.split()
            values=list(map(int,r))
            if tag=='row':
                demand(len(values)==8 and len(pending)==values[-1])
                demand(all(a==m and proj37(decode(word))==b for a,word in pending))
                pending=[]
                table.append((m,b))
                data.append(values)
            else:
                demand(tag=='test' and project(decode(b),3)==TRIPLES[i])
                n,t,pp=values[0],values[1:8],values[8:]
                demand(prod(pp)==n)
                pending.append((m,b))
                candidates.append([m,b,n,t,pp])
        demand(table==records() and not pending and list(map(sum,zip(*data)))==totals)
    demand(len(candidates)==2663)
    return candidates


def full(candidates,K):
    primes={p for a,b,n,t,pp in candidates for p in pp if unpinned(p)}
    demand(len(primes)==1769 and primes<=set(K))
    subset={p:K[p]for p in primes}
    text=json.dumps(subset,sort_keys=True,separators=(',',':'))
    demand(sha256(text.encode()).hexdigest()==EVIDENCE['all'])
    demand(all(K[p]==t for p,t in SHORT.items()))
    found=[row for row in candidates if any(tests(row[3],row[4],K))]
    demand(sorted(found)==sorted(EVIDENCE['targets']))
    print('reflection: 17 triples, 2663 rows, 1769 primes, 12 exceptional inputs')


def replay(cache,K):
    dat=cache.folder/'reflection-input'
    dat.write_bytes((DIR/'cosines.txt').read_bytes().rstrip()+b'\n'+(DIR/'six-three.pairs').read_bytes())
    paths={i:cache.job(f'reflection-{i}',[cache.compile('reflection'),i],stdin=dat)for i in TASKS}
    rows=read(paths)
    extra={p for m,b,n,t,pp in rows for p in pp if unpinned(p) and p not in K}
    path=cache.folder/'extra-primes'
    path.write_text(''.join(str(p)+'\n'for p in sorted(extra) if order(p)!=4))
    more=cache.job('extra-symbols',[cache.compile('symbols')],stdin=path)
    K=dict(K)
    for line in more.read_text().splitlines():
        p,*v=map(int,line.split())
        K[p]=v
    for p in extra:
        if order(p)==4:K[p]=json.loads(json.dumps(quadratic.find(p)))
    full(rows,K)


if __name__=='__main__':
    verify()
