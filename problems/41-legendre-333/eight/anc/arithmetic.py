"""Check eight disagreements without assuming any multiplier.

This standalone verifier uses only integer arithmetic and the Python standard
library. Each input line gives the two multisets, then one of E (parity),
U (coprime divisor), G (fixed primes), F (full factorization). For F the
largest prime is implicit. A vertical bar introduces vectors and any
odd-degree factors as JSON. The associated prime certificates must be
verified before drawing a conclusion.
"""
from collections import Counter
from functools import cache,lru_cache
from itertools import product
from math import comb,prod,gcd
import lzma,json

ALPHABET='0123456789abcdefghijklmnopqrstuvwxyz_'
INV=[0]+[pow(i,-1,37) for i in range(1,37)]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def divides(a,f,p):
    b=a[:]
    d=len(f)-1
    while len(b)>d:
        h=b.pop()
        for j in range(d):b[j-d]=(b[j-d]-h*f[j])%p
    return not any(k%p for k in b)


def size(d):
    # Count pairs of disjoint supports of sizes j,k containing 0,1
    # respectively, then positive compositions on the two supports.
    n,m=(d+1)//2,d//2
    return sum(comb(35,j-1)*comb(36-j,k-1)*comb(n-1,j-1)*comb(m-1,k-1)
               for j in range(1,n+1) for k in range(1,m+1))


def parity_inverse(x):
    # z has even sum. The other equations are the first 36 cyclic
    # coefficients of x*z=b modulo 2. Row reduction gives a left inverse.
    a = [sum((x[(i-j)%37]%2)<<j for j in range(37)) for i in range(36)]
    a.append((1<<37)-1)
    rhs = [1<<j for j in range(36)] + [0]
    for i in range(37):
        pivot = next((j for j in range(i,37) if a[j]>>i&1),None)
        require(pivot is not None, "singular parity map")
        for data in (a,rhs):
            data[i],data[pivot] = data[pivot],data[i]
        for j in range(37):
            if j!=i and a[j]>>i&1:
                a[j] ^= a[i]
                rhs[j] ^= rhs[i]
    require(a==[1<<i for i in range(37)], "parity inverse")
    return rhs


def valuation(n,p,cap):
    k = 0
    while k<cap and n%p==0:
        n //= p
        k += 1
    return k


def value(v,root,m):
    y = 0
    for a in reversed(v):
        y = (y*root+a)%m
    return y


def split_prime(t,p,e):
    # Use primitive 37th roots modulo p^e. Only valuations up to e matter.
    m = p**e
    for j in range(2,p):
        z = pow(j,(p-1)//37*p**(e-1),m)
        if z%p!=1:
            break
    require(pow(z,37,m)==1 and z%p!=1, "lifted root")
    total = 0
    for k in range(1,19):
        r,s = pow(z,k,m),pow(z,37-k,m)
        u,v = value(t,r,m),value(t,s,m)
        require(u==v, "opposite evaluations")
        f = valuation(u,p,e)
        if f:
            yield p,m,r,s,f
            total += f
    require(total==e, "split-prime valuation total")


def lucas(p,a,fs):
    require(1<a<p and prod(fs)==p-1 and pow(a,p-1,p)==1,'Lucas power')
    for q in set(fs):
        require(gcd(p,pow(a,(p-1)//q,p)-1)==1,'Lucas order')


def small_primes():
    # Sieve first. Subsequent lines are a witness and indices into
    # the primes already verified, starting with index zero for 2.
    sieve=bytearray(b'\1')*100001
    for i in range(2,317):
        if sieve[i]:sieve[i*i::i]=bytes(len(sieve[i*i::i]))
    return [i for i in range(2,len(sieve)) if sieve[i]]


def images(a,b):
    # Include interchange. Fix one site of each sign, in order, to be 0,1.
    require(len(a)==len(b)==4 and set(a).isdisjoint(b),'signed support')
    opts=set()
    for pos,neg in ((a,b),(b,a)):
        for i,j in product(set(pos),set(neg)):
            u=INV[(j-i)%37]
            v=sorted((r-i)*u%37 for r in pos)+sorted((r-i)*u%37 for r in neg)
            opts.add(bytes(v))
    return min(opts),len(opts)


@cache
def powers():
    p=207*37*2**146+1
    lucas(p,10,[2]*146+[3,3,23,37])
    require(p>334**18,'modulus')
    g=pow(10,(p-1)//37,p)
    require(g!=1 and pow(g,37,p)==1,'evaluation root')
    return p,[[pow(g,i*j,p) for j in range(37)] for i in range(37)]


def norm(a,b):
    # All 18 conjugates are positive and at most 334. Recover the
    # integer from its residue at one prime larger than 334^18.
    p,rows=powers()
    u,v,w,z=a
    r,s,h,d=b
    y=[t[u]+t[v]+t[w]+t[z]-t[r]-t[s]-t[h]-t[d] for t in rows]
    q=1
    for j in range(1,19):
        q=q*(334-y[j]*y[-j])%p
    require(270**18<=q<=334**18 and q%37==1,'positive real norm')
    return q


def target(a,b):
    x=[a.count(i)-b.count(i) for i in range(37)]
    t=[334]+[0]*36
    for u,v,j in ((a,a,-1),(b,b,-1),(a,b,1),(b,a,1)):
        for i,k in product(u,v):t[i-k]+=j
    return x,t


def common(t,p):
    # The cyclotomic polynomial is square-free modulo p != 37.
    f=[1]*37
    g=[a%p for a in t]
    while g and not g[-1]:g.pop()
    while g:
        m=pow(g[-1],-1,p)
        while len(f)>=len(g):
            c=f[-1]*m%p
            for j in range(-len(g),0):f[j]=(f[j]-g[j]*c)%p
            while f and not f[-1]:f.pop()
        f,g=g,f
    return [i*pow(f[-1],-1,p)%p for i in f]


@lru_cache(8192)
def degree(p):
    require(p!=37,'unramified prime')
    return next(i for i in range(1,37) if pow(p,i,37)==1)


@lru_cache(20000)
def symbol(p,r):
    # Evaluate 1+r+...+r^(i-1) as a quotient of differences.
    h=pow(r-1,-1,p)
    y=1
    for i in range(1,37):
        y=y*pow((pow(r,i,p)-1)*h%p,pow(i,4,37),p)%p
    w=pow(y,(p-1)//37,p)
    return next(i for i in range(37) if pow(r,i,p)==w)


def cubic_pair(p,k,t,f,g):
    d=degree(p)
    require(d==k and d>1 and d%2 and f!=g,'paired degrees')
    # Every irreducible factor of Phi_37 has degree d at p, so
    # divisibility already guarantees irreducibility at this degree.
    for a in (f,g):
        require(len(a)==d+1 and a[-1]==1 and all(type(v) is int and 0<=v<p for v in a),
                'monic factor')
        require(divides([1]*37,a,p) and divides(t,a,p),'factor divides')
    require([v*pow(f[0],-1,p)%p for v in reversed(f)]==g,'reciprocal factors')


def recover(x,t,b,bits):
    # b = y * (delta_i - delta_j). Solve via the weighted sum along a
    # step of size i-j. Its order is 37, so the sum of y fixes the offset.
    require(sum(bits)==2 and sum(z*z for z in b)<1080,'two sites')
    ans=set()
    r,s=[i for i,u in enumerate(bits) if u]
    for i,j in ((r,s),(s,r)):
        # b[k+i] = y[k] - y[k+(i-j)]. Summing the 37 differences
        # with weights 36,35,...,0 gives 37*y[k]-sum(y).
        y=[]
        for k in range(37):
            w=1+sum((36-h)*b[(k+h*(i-j)+i)%37] for h in range(36))
            if w%37:break
            y.append(w//37)
        if len(y)<37:continue
        require(sum(y)==1 and all(y[k-i]-y[k-j]==u for k,u in enumerate(b)),'recovery')
        if any(abs(u)+abs(v)>9 or not (u+v)%2 for u,v in zip(x,y)):continue
        if any(sum(y[k]*y[k-h] for k in range(37))!=t[h]-9 for h in range(37)):continue
        for h in range(37):
            require(sum((x[k]+y[k])*(x[k-h]+y[k-h])+(y[k]-x[k])*(y[k-h]-x[k-h])
                        for k in range(37))==668*(h==0)-18,'both projected rows')
        ans.add(tuple(y))
    return ans


def vectors(x,t,factors,extra):
    linear=[]
    fixed=[]
    free={}
    for p,k in factors.items():
        d=degree(p)
        require(k%d==0,'order')
        if d==1:
            linear.extend(split_prime(t,p,k))
        elif d%2==0:
            f=common(t,p)
            if extra:require(len(f)-1==k,'multiplicity of fixed primes')
            fixed.append((p,f))
        else:
            free[p]=k
    # All nonsplit primes have symbol zero. The two conjugate
    # evaluations of a split prime have opposite symbols.
    chi=[symbol(p,r%p) for p,m,r,s,k in linear]
    allowed={u for u in product(*(range(k+1) for p,m,r,s,k in linear))
             if sum(c*(2*i-pair[4]) for c,i,pair in zip(chi,u,linear))%37==0}
    if not extra:
        require(not allowed,'missing short vectors')
        return 'character',0,None,[]
    groups,pairs=extra
    for p,f,g in pairs:cubic_pair(p,free.pop(p),t,f,g)
    require(not free,'unassigned odd degree')
    todo={u+v for u in allowed for v in product((0,1),repeat=len(pairs))}
    count=len(todo)
    require(count and groups,'number of test vectors')
    inv=parity_inverse(x)
    gaps=[]
    candidates=set()
    for b in groups:
        require(len(b)==37 and all(type(i) is int for i in b) and sum(b)==0,'test vector')
        require(all(divides(b,f,p) for p,f in fixed),'fixed prime')
        choices=[]
        for p,m,r,s,k in linear:
            lo=k-valuation(value(b,s,m),p,k)
            hi=valuation(value(b,r,m),p,k)
            choices.append(range(lo,hi+1))
        for p,f,g in pairs:
            choices.append([i for i,h in enumerate((f,g)) if divides(b,h,p)])
        require(all(choices),'split divisibility')
        todo.difference_update(product(*choices))
        mask=sum((v%2)<<i for i,v in enumerate(b))
        u=[(mask&r).bit_count()%2 for r in inv]
        require(sum(u)%2==0 and all((sum(x[i-j] for j,c in enumerate(u) if c)-v)%2==0
                                    for i,v in enumerate(b)),'binary preimage')
        gap=270*sum(u)-sum(i*i for i in b)
        if gap>0:
            gaps.append(gap)
        else:
            candidates.update(recover(x,t,b,u))
    require(not todo,'missing orientation')
    return 'vectors',count,min(gaps,default=None),sorted(candidates)


def check(a,b,line,used):
    if line=='E':
        require(all(v%2==0 for v in target(a,b)[0]),'even')
        return 'even',0,None,[]
    q=norm(a,b)
    digits,sep,extra=line.partition('|')
    mode,*ids=digits.split()
    ids=list(map(int,ids))
    require(all(i>=2 for i in ids),'factor')
    if mode=='U':
        d,=ids
        require(not sep and q%d==0 and gcd(d,q//d)==1 and d%37!=1,'norm residue')
        return 'unitary',0,None,[]
    if mode=='G':
        p,=ids
        k=valuation(q,p,q.bit_length())
        used.add(p)
        require(not sep and k>0 and degree(p)%2==0 and
                len(common(target(a,b)[1],p))-1>k,'fixed primes')
        return 'fixed',0,None,[]
    p,r=divmod(q,prod(ids))
    require(mode=='F' and p>=2 and not r,'factorization')
    ids.append(p)
    used.update(ids)
    if sep:
        extra=json.loads(extra)
        require(type(extra) is list and len(extra)==2,'vector record')
    return vectors(*target(a,b),Counter(ids),extra)


def strip(path):
    counts=Counter()
    marked=0
    minimum=None
    used=set()
    keys=[]
    solutions=[]
    with lzma.open(path,'rt',encoding='ascii') as f:
        for j,line in enumerate(f):
            word,record=line.strip().split(' ',1)
            v=tuple(ALPHABET.index(z) for z in word)
            a,b=v[:4],v[4:]
            key,n=images(a,b)
            keys.append(key)
            marked+=n
            label,count,g,opts=check(a,b,record,used)
            counts[label]+=1
            counts['choices']+=count
            if g is not None:minimum=g if minimum is None else min(g,minimum)
            for y in opts:solutions.append([word,list(y)])
    require(len(set(keys))==len(keys),'duplicate orbit in strip')
    return b''.join(keys),marked,counts,minimum,sorted(used),solutions
