"""One-sided descent at 111. No lattice software is needed.

verify() checks the 193 exceptional inputs and every short vector.
full() starts at the six-orbit census and recomputes the residue symbols.
All choices of primes, including residue degrees, enter the finite sums.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import gcd, prod
from pathlib import Path
import json

import quadratic
import six37
from lift import demand
from four import determinant

DIR=Path(__file__).resolve().parents[1]/'evidence'
PROOF=json.loads((DIR/'mixed111.json').read_text())
CLOSURE=json.loads((DIR/'mixed-witnesses.json').read_text())
SMALL={int(k):v for k,v in PROOF['small_symbols'].items()}
ORDER=[6]+six37.Z
SUMS=((13,-15,3),(-9,-1,11),(-11,1,11),(-13,-1,15),(-1,-1,3))
MOD=(37,37,19,19)
ZERO=(0,0,0,0)
cache=lru_cache(None)


def rotate(x,i):
    return x[i:]+x[:i]


def least(m):
    return min(rotate(m,i)for i in range(6))


def orbits():
    xs=(DIR/'six-orientations.txt').read_text().split()
    demand(len(xs)==61 and {least(x)for x in xs}=={m for m,y in six37.records()})
    for s in (15,17):
        # Linear coefficient of the unit modulo (1-theta)^2.
        char={pow(2,i,37):pow(s,i,19) for i in range(36)}
        demand(sum(r*char[r%37]*(1 if r%3==1 else -1)
                   for r in range(111) if gcd(r,111)==1)%19==0)
        demand(pow(s,12,19)!=1 and pow(s,18,19)==1)
    for s in SUMS:
        a,b,c=s
        x,y=(a-c)//2,(b-c)//2
        demand((167-x*x+x*y-y*y)%37)
    return set(xs)


@cache
def orient(m):
    return sorted({s[0]+rotate(s[1:],i)for x,s in six37.records()
                   for i in range(12) if rotate(x,i%6)==m})


def unpack(word):
    v=[2*int(i)-3 for i in word]
    demand(len(v)==21 and set(v)<={-3,-1,1,3})
    return list(zip(v[::3],v[1::3],v[2::3]))


def coordinates(y):
    v=unpack(y)
    return [list(w) for w in zip(*[((a-c)//2,(b-c)//2)for a,b,c in v])]


@cache
def target(y):
    a,b=([r[j]for j in ORDER]for r in coordinates(y))
    return [167*(s==0)-sum((a[i]-b[i])*a[(i+s)%37]+b[i]*b[(i+s)%37]
                            for i in range(37)) for s in range(37)]


@cache
def order(p):
    return next(i for i in range(1,37)if pow(p,i,37)==1)


def variable(p):
    return order(p)%3!=0 and p%111!=110


@cache
def ray(p,z):
    a=sum((-1)**i*pow(z,pow(2,i,37),p) for i in range(36))%p
    demand(a*a%p==37%p)
    u=(5+a)*pow(5-a,-1,p)*pow((6+a)*pow(6-a,-1,p),21,p)%p
    h=pow(u,(p-1)//37,p)
    return next(i for i in range(37)if pow(z,i,p)==h)


@cache
def ev(p,k,x):
    # Lift x=z+z^-1 using the polynomial 1+sum_{i=1}^18 (z^i+z^-i).
    q=p**k
    for _ in range(k-1):
        u,v=2,x
        du,dv=0,1
        val,der=1+x,1
        for j in range(2,19):
            du,dv=dv,(v+x*dv-du)%q
            u,v=v,(x*v-u)%q
            val+=v
            der+=dv
        x=(x-val*pow(der,-1,q))%q
    tr=[]
    for j in range(18):
        tr.append(x)
        x=(x*x-2)%q
    demand(x==tr[0] and (sum(tr)+1)%q==0)
    return [sum(tr[i::6])%q for i in range(6)]


def places(word,p,k,K):
    # Output representatives of Frobenius orbits on real periods,
    # and the exponent of T at each of them.
    x,y=coordinates(word)
    if order(p)==4:
        # At these places the trace lies in F_(p^2), and f=2.
        d,add,neg,mul,_,_=quadratic.prepare(p)
        demand(k==2 and d==K[p][0])
        a=tuple(K[p][1])
        tr=[]
        for j in range(18):
            tr.append(a)
            a=add(mul(a,a),(-2,0))
        demand(a==tr[0])
        c=[add(add(tr[i],tr[i+6]),tr[i+12])for i in range(6)]
        def val(r,t):
            a=(r[6]%p,0)
            for j in range(6):
                a=add(a,mul((r[j],0),c[(t+j)%6]))
            return a
        out=[]
        for t in range(3):
            a,b=val(x,t),val(y,t)
            if add(mul(a,a),add(neg(mul(a,b)),mul(b,b)))==(167%p,0):
                out.append((t,1))
        demand(len(out)==1)
        return out
    v=ev(p,k,K[p][1])
    out=[]
    for t in range(6):
        a,b=(r[6]+sum(r[i]*v[(i+t)%6] for i in range(6))for r in (x,y))
        r=167-a*a+a*b-b*b
        e=sum(r%p**i==0 for i in range(1,k+1))
        if e:out.append((t,e))
    demand(sum(e for t,e in out)==k)
    return out


def entries(p,t,e,K):
    # Each tuple is (valuation offset for N/T, omega orientation).
    if order(p)==4:
        z,w,c=0,1,0
        a,b=K[p][3]
        base=p*p
    else:
        z,_,w,c,a,b=K[p]
        base=p
    if w:
        d=next(i for i in range(1,19)if pow(base,i,19)==1)
        a=a*pow(d,-1,19)%19
        b=b*pow(d,-1,19)%19
    r=ray(p,z) if z else 0
    if z and w:
        poss=[(i+j-e,i-j)for i,j in product(range(e+1),repeat=2)]
    elif z:
        poss=[(2*i-e,0)for i in range(e+1)]
    else:
        demand(w)
        poss=[(0,2*i-e)for i in range(e+1)]
    rows=[]
    for h in (t,t+12,t+24):
        cols=(c*pow(2,31*h,37),r*pow(2,17*h,37),a*pow(15,h,19),b*pow(17,h,19))
        rows.append([tuple(x*v for x,v in zip(cols,(i,i,j,j)))for i,j in poss])
    out=defaultdict(list)
    for indices in product(range(len(poss)),repeat=3):
        terms=zip(*(u[i]for u,i in zip(rows,indices)))
        out[tuple(sum(v)%m for v,m in zip(terms,MOD))].append(
            tuple(poss[i]for i in indices))
    return out


def exceptions(K):
    @cache
    def local(p,t,e):
        return entries(p,t,e,K)

    def run(word,pp):
        parts=[(p,t,e)for p,k in Counter(pp).items() if variable(p)
               for t,e in places(word,p,k,K)]
        parts.sort(key=lambda s:len(local(*s)))
        if not parts:return []
        boxes=[local(*s)for s in parts]
        found=[]
        for keys in product(*boxes[:-1]):
            needed=tuple(-sum(k[j]for k in keys)%m for j,m in enumerate(MOD))
            if needed not in boxes[-1]:continue
            for choices in product(*(b[k]for b,k in zip(boxes,keys+(needed,)))):
                if all(len(set(v))==1 for v in choices):continue
                found.append(tuple((*a,b) for a,b in zip(parts,choices)))
        return found
    return run


def delta(c):
    # sigma(z)=z^10=z^(2^24). Record valuations at all 36 embeddings.
    vals={}
    for p,a,e,b in c:
        for i,(x,_) in enumerate(b):
            q=b[(i+2)%3][0]-x
            if not q:continue
            demand(p%37==1)
            v=vals.setdefault(p,[0]*36)
            j=(a+12*i)%36
            demand(v[j]==v[(j+18)%36]==0)
            v[j],v[(j+18)%36]=q,-q
    return min(tuple((p,tuple(rotate(v,k)))for p,v in sorted(vals.items()))
               for k in range(36))


def delta_check(terms,vec,K):
    den=1
    for p,v in terms:
        e=max(v)
        demand(e>0 and min(v)==-e)
        den*=p**e
        q=p**(2*e)
        z=K[p][0]
        for _ in range(2*e):
            z=(z-(pow(z,37,q)-1)*z*pow(37,-1,q))%q
        demand(z%p!=1 and pow(z,37,q)==1)
        for j,t in enumerate(v):
            a=pow(z,pow(2,j,37),q)
            demand(sum(u*pow(a,i,q)for i,u in enumerate(vec))%p**(e+t)==0)
    demand(len(vec)==37 and sum(vec)==0 and den%3)
    demand(sum(z%3!=0 for z in vec)*den**2>sum(z*z for z in vec))


# All polynomials below have ascending coefficients. The modulus may be p^2
# when the divisor is monic.
PHI=[1]*37


def trim(u):
    while u and u[-1]==0:u.pop()
    return u


def divide(x,y,p):
    a=trim([v%p for v in x])
    b=trim([v%p for v in y])
    q=[0]*max(0,len(a)-len(b)+1)
    r=pow(b[-1],-1,p)
    while len(a)>=len(b):
        j=len(a)-len(b)
        q[j]=r*a[-1]%p
        for k,w in enumerate(b):
            a[k+j]=(a[k+j]-q[j]*w)%p
        trim(a)
    return q,a


def rem(x,y,p):
    return divide(x,y,p)[1]


def common(x,y,p):
    x=trim([v%p for v in x])
    y=trim([v%p for v in y])
    while y:
        x,y=y,rem(x,y,p)
    return [k*pow(x[-1],-1,p)%p for k in x]


def mul(x,y,g,p):
    z=[0]*(len(x)+len(y))
    for i,a in enumerate(x):
        for j,b in enumerate(y):z[i+j]+=a*b
    return rem(z,g,p)


def power(x,k,g,p):
    y=[1]
    while k:
        if k%2:y=mul(y,x,g,p)
        k//=2
        if k:x=mul(x,x,g,p)
    return y


def reciprocal(g,p):
    return tuple(i*pow(g[0],-1,p)%p for i in reversed(g))


@cache
def factors(y,p):
    d=order(p)
    demand(d in (1,3,9))
    u=common(PHI,target(y),p)
    f=max(3,d)
    demand(len(u)==2*f+1)
    if d==1:
        z=SMALL[p][0]
        r=next(pow(z,i,p)for i in range(1,37) if not rem(u,[-pow(z,i,p),1],p))
        v=[1]
        for k in (1,10,26):v=mul(v,[-pow(r,k,p),1],u,p)
    else:
        for j in range(p):
            a=power([j,1],(p**d-1)//2,u,p)
            a[0]=(a[0]-1)%p
            v=common(u,trim(a),p)
            if len(v)==d+1:break
    g=tuple(v)
    w=reciprocal(g,p)
    demand(len(g)==f+1 and common(g,w,p)==[1])
    demand(not rem(u,g,p) and not rem(u,w,p))
    return g,w


def possibilities(y,pp,case):
    # Fix only the support of the divisor of eta at split p, allowing
    # either sign on that support. This deliberately enlarges the set.
    need=set()
    for p,a,e,b in case:
        x={z[0]for z in b}
        demand(len(x)==1)
        if x!={0}:
            demand(p%37==1 and pp.count(p)==e==1)
            need.add(p)
    parts=[]
    for p in sorted(set(pp)):
        d=order(p)
        if d%2==0 or (d==1 and p not in need):continue
        demand(d in (1,3,9) and pp.count(p)==d//gcd(d,6))
        a=[(p,g) for g in factors(y,p)]
        if d>1 and p%3==1:a.append(None)
        parts.append(a)
    return {tuple(a for a in row if a)for row in product(*parts)}


def cyc(a,b):
    return [sum(x*b[j-i]for i,x in enumerate(a))for j in range(37)]


def residues(s):
    y=[2*int(s[0])-9]*37
    for i in range(36):y[pow(2,i,37)]=2*int(s[1+i%12])-9
    demand(sum(y)==1)
    return y


@cache
def inverse(s):
    # Invert Y in F3[C_37] by row reduction. Verify the product explicitly.
    y=residues(s)
    a=[[y[i-j]%3 for j in range(37)]+[int(not i)]for i in range(37)]
    for i in range(37):
        j=next(j for j in range(i,37) if a[j][i])
        a[j],a[i]=a[i],a[j]
        if a[i][i]==2:a[i]=[-x%3 for x in a[i]]
        for j in range(37):
            if j!=i and a[j][i]:
                a[j]=[(x-a[j][i]*t)%3 for x,t in zip(a[j],a[i])]
    g=[x[-1] for x in a]
    demand([x%3 for x in cyc(g,y)]==[1]+[0]*36)
    return g


@cache
def lift(g,p):
    # Newton step in (Z/p^2)[X]/g, for X^37-1.
    q=p*p
    u=power([0,1],37,g,q)
    u[0]-=1
    a=mul([0,-pow(37,-1,q)],u,g,q)+[0,0]
    a[1]+=1
    a=rem(a,g,q)
    demand(power(a,37,g,q)==[1] and rem(a,g,p)==[0,1])
    return a


def divisibilities(b,p,g):
    # At all places except g* require p. At g additionally require p^2.
    c,v=divide(PHI,reciprocal(g,p),p)
    demand(not v and not rem(b,c,p))
    x=lift(g,p)
    r=[]
    for t in b[::-1]:
        r=mul(r,x,g,p*p) or [0]
        r[0]=(r[0]+t)%(p*p)
    demand(not trim(r))


def eta_check(ch,s,b):
    demand(len(b)==37 and not sum(b))
    for p,g in ch:divisibilities(b,p,g)
    D=prod(p for p,g in ch)
    a=residues(s)
    v=cyc(cyc(b,a[:1]+a[:0:-1]),inverse(s))
    demand(D%3 and sum(t%3!=0 for t in v)*D**2>sum(t*t for t in b))


def conjcorr(u):
    a,b=u[:37],u[37:]
    return ([sum((a[i]-b[i])*a[(i+j)%37]+b[i]*b[(i+j)%37]
                 for i in range(37)) for j in range(37)],
            [sum(a[i]*b[(i+j)%37]-b[i]*a[(i+j)%37]
                 for i in range(37)) for j in range(37)])


@cache
def short(q):
    word,u,f,g=PROOF['V'][str(q)]
    demand(PROOF['rows'][word][1]==q)
    t=target(word)
    demand(len(u)==74 and not sum(u[:37]) and not sum(u[37:]))
    demand(len(f)==len(g)==37 and not sum(f) and not sum(g))
    demand(conjcorr(u)==(cyc(t,f),cyc(t,g)))
    return t,u,f[0]


def divides(u,ch,case):
    # At a cubic in ch require both coefficients to vanish. For a split
    # omega use the prescribed root and both reciprocal z embeddings.
    for p,g in ch:
        if rem(u[:37],g,p) or rem(u[37:],g,p):return False
    for p,a,e,b in case:
        z,v,w,*_=SMALL[p]
        demand(p%111 in (1,73) and w and e==1)
        for i,(x,y)in enumerate(b):
            demand(not x and abs(y)==1)
            h=v
            for _ in range(a+12*i):h=(h*h-2)%p
            k=pow(w,y%3,p)
            if rem([r+k*s for r,s in zip(u[:37],u[37:])],[1,-h,1],p):return False
    return True


def final_check(y,s,q,pp,ch,c):
    demand(sorted(pp)==sorted([p for p,g in ch]+[p for p,a,e,v in c]))
    demand(all(order(p)==3 and len(g)==4 for p,g in ch))
    t,u,n=short(q)
    for k in range(1,37):
        if target(y)!=[t[k*j%37]for j in range(37)]:continue
        a,b=([z[i*k%37]for i in range(37)]for z in (u[:37],u[37:]))
        for x,w in ((a,b),([i-j for i,j in zip(a,b)],[-i for i in b])):
            if not divides(x+w,ch,c):continue
            v=cyc([i+j for i,j in zip(x,w)],inverse(s))
            wt=sum(z%3!=0 for z in v)
            if wt>n:return n,wt
    raise ValueError(('missing final vector',y,s,q,ch,c))


def verify():
    labels=orbits()
    test=exceptions(SMALL)
    needed=set()
    buckets=defaultdict(set)
    totals=Counter()
    words=PROOF['rows']
    demand(len(words)==193)
    for y,(m,q,pp)in words.items():
        v=unpack(y)
        demand(m in labels and [sum(t)for t in v]==[2*int(i)-9 for i in m]+[1])
        demand(tuple(6*sum(t[:-1])+t[-1]for t in zip(*v))in SUMS)
        t=target(y)
        mat=[[sum(t[(u-w)%37]-t[-w] for w in c) for c in six37.C]
             for u in (1,2,4,8,16,32)]
        demand(q==determinant(mat)==prod(pp) and gcd(q,111)==1)
        cases=test(y,pp)
        demand(cases)
        for c in cases:
            h=delta(c)
            totals[bool(h)]+=1
            if h:
                needed.add(h)
                continue
            # Group equal signatures of eta before expanding the choices.
            key=tuple(sorted((p,a,b[0][0]) for p,a,e,b in c if b[0][0]))
            buckets[y,key].add(c)
    dct={tuple((p,tuple(x)) for p,x in d):v for d,v in PROOF['delta']}
    demand(set(dct)==needed and len(dct)==11 and totals=={True:246,False:1098})
    for h,b in dct.items():delta_check(h,b,SMALL)
    print(len(words),'words,',sum(totals.values()),'nonconstant assignments,',
          totals[True],'excluded by',len(needed),'quotient certificates')
    tests={(tuple((p,tuple(g))for p,g in ch),s):v for ch,s,v in CLOSURE}
    used=set()
    hits=[]
    n=0
    seen=set()
    for (y,key),cs in buckets.items():
        m,q,pp=words[y]
        cc=possibilities(y,pp,next(iter(cs)))
        for ch,s in product(cc,orient(m)):
            r=(ch,s)
            seen.add(r)
            if r in tests:
                if r not in used:eta_check(ch,s,tests[r])
                used.add(r)
                n+=1
            else:hits.append((y,q,pp,ch,s,cs))
    demand(len(buckets)==181 and len(seen)==585 and len(used)==len(CLOSURE))
    demand(set(tests)==used and n==1074 and len(hits)==12)
    print('eta:',len(buckets),'supports,',n,'exclusions and',len(hits),'remaining')
    last=Counter()
    for y,q,pp,ch,s,cs in hits:
        if q==163045556521:
            demand(pp.count(233)==2 and pow(233,3,111)==110)
            demand(len(common(PHI,target(y),233))==13)
            last['self']+=1
        else:
            for c in cs:last[final_check(y,s,q,pp,ch,c)]+=1
    demand(last=={'self':6,(11,26):12,(12,27):24})
    print('last tests (energy, weight):',last)



def rows(paths):
    labels=orbits()
    for path,(check,last) in zip(paths,PROOF['first']):
        demand(sha256(path.read_bytes()).hexdigest()==check)
        seen=set()
        with path.open() as fp:
            for line in fp:
                m,y,q,*pp=line.split()
                if m=='first':
                    demand(list(map(int,line.split()[1:]))==last and len(seen)==last[-1])
                    demand(not fp.read())
                    break
                demand(m in labels and y not in seen)
                seen.add(y)
                pp=list(map(int,pp))
                demand(prod(pp)==int(q))
                yield m,y,int(q),pp
            else:raise ValueError(path)


def primes(paths):
    demand(len(paths)==len(PROOF['first'])==5)
    return sorted({p for m,y,q,pp in rows(paths) for p in pp if variable(p)})


def full(paths,symbols):
    pset=primes(paths)
    demand(len(pset)==13270)
    demand(sha256(symbols.read_bytes()).hexdigest()==PROOF['symbol_digest'])
    K={p:v for p,*v in (list(map(int,line.split()))for line in symbols.read_text().splitlines())}
    demand(sorted(K)==[p for p in pset if order(p)!=4])
    for p,(z,x,w,c,a,b) in K.items():
        demand(bool(z)==(p%37==1) and bool(w)==(p%3==1))
        if z:demand(z!=1 and pow(z,37,p)==1 and (x*z-z*z-1)%p==0)
        if w:demand(w!=1 and pow(w,3,p)==1)
        demand(0<=c<37 and 0<=a<19 and 0<=b<19)
    raw={p:quadratic.find(p) for p in pset if order(p)==4}
    s=json.dumps(raw,sort_keys=True,separators=(',',':'))
    demand(sha256(s.encode()).hexdigest()==PROOF['over_digest'])
    K.update({int(p):v for p,v in json.loads(s).items()})
    demand(all(K[p]==v for p,v in SMALL.items()))
    test=exceptions(K)
    result={}
    n=0
    for m,y,q,pp in rows(paths):
        n+=1
        if test(y,pp):result[y]=[m,q,pp]
    demand(n==61041 and result==PROOF['rows'])
    print('verified symbols at',len(pset),'rational primes,',n,'rows and',len(result),'exceptions')
    return K


def replay(cache):
    table=DIR/'cosines.txt'
    p=cache.folder/'mixed111-input'
    p.write_bytes(table.read_bytes().rstrip()+b'\n'+(DIR/'six-orientations.txt').read_bytes())
    first=[cache.job(f'mixed111-{k}',[cache.compile('first6'),k],stdin=p)for k in range(5)]
    q=cache.folder/'symbol-primes'
    q.write_text(''.join(str(x)+'\n' for x in primes(first) if order(x)!=4))
    symbols=cache.job('mixed111-symbols',[cache.compile('symbols')],stdin=q)
    return full(first,symbols)


if __name__=="__main__":
    verify()
