"""Finite checks for the standard period theorems. Python 3.10+, standard library."""
from itertools import product
from math import comb, gcd, sqrt
from time import process_time

if not __debug__:
    raise SystemExit("Run with assertions enabled")

start = process_time()


def checkpoint(label):
    print(f"{label}   cpu={process_time()-start:.3f}s", flush=True)


# Integer and prime-field polynomials use ascending coefficients.
# Polynomials are trimmed. Words in the signed quotient have length k.
def trim(a):
    i = len(a)
    while i and not a[i-1]:
        i -= 1
    return tuple(a[:i])


def plus(a, b, p, scale=1):
    c = list(a) + [0]*max(0, len(b)-len(a))
    for i, v in enumerate(b):
        c[i] += scale*v
    if p:
        c = [i % p for i in c]
    return trim(c)


def times(a, b, p):
    if not a or not b:
        return ()
    if len(a)>len(b):
        a,b = b,a
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] += x*y
    if p:
        c = [i % p for i in c]
    return trim(c)


def divide(a, b, p):
    a = list(trim(a))
    b = trim(b)
    assert b
    q = [0]*max(0,len(a)-len(b)+1)
    inv = pow(b[-1],-1,p)
    while len(a)>=len(b):
        i = len(a)-len(b)
        t = q[i] = a[-1]*inv % p
        for j,c in enumerate(b):
            a[i+j] = (a[i+j]-t*c) % p
        while a and a[-1]==0:
            a.pop()
    return trim(q), tuple(a)


def exact(a,b,p):
    q,r = divide(a,b,p)
    assert not r
    return q


def rem(a,b,p):
    return divide(a,b,p)[1]


def common(a,b,p):
    a,b = trim(a), trim(b)
    while b:
        a,b = b,rem(a,b,p)
    return times(a,(pow(a[-1],-1,p),),p) if a else ()


def inverse(a,m,p):
    r,t = m,rem(a,m,p)
    x,y = (),(1,)
    while t:
        q,u = divide(r,t,p)
        r,t,x,y = t,u,y,plus(x,times(q,y,p),p,-1)
    assert len(r)==1
    return rem(times(x,(pow(r[0],-1,p),),p),m,p)


def merge(f,m,g,n,p):
    # General polynomial CRT, including noncoprime powers.
    d = common(m,n,p)
    a,b = exact(m,d,p),exact(n,d,p)
    c = exact(plus(g,f,p,-1),d,p)
    if b==(1,):
        assert rem(plus(f,g,p,-1),n,p)==()
        return f,m
    u = rem(times(c,inverse(a,b,p),p),b,p)
    v,L = plus(f,times(m,u,p),p),times(m,b,p)
    assert rem(plus(v,g,p,-1),n,p)==() and rem(plus(v,f,p,-1),m,p)==()
    return v,L


def power(f,e,p):
    out = (1,)
    while e:
        if e&1:
            out = times(out,f,p)
        e //= 2
        if e:
            f = times(f,f,p)
    return out


def mon(j):
    return (0,)*j + (1,)


def binom(k,t,p):
    return ((-t)%p,) + (0,)*(k-1) + (1,)


def fold(a,k,t,p=None,offset=0):
    b = [0]*k
    for i,x in enumerate(a):
        q,j = divmod(i+offset,k)
        b[j] += -x if t<0 and q%2 else x
    return tuple(x%p for x in b) if p else tuple(b)


def star(a,k,t,p=None):
    return fold(a[::-1],k,t,p,1-len(a))


def qmul(a,b,k,t,p=None):
    return fold(times(a,b,p),k,t,p)


def norm(u,v,k,t):
    return fold(plus(times(u,star(u,k,t),None),times(v,star(v,k,t),None),None),k,t)


def polar(u,v,k,t):
    return tuple(-i for i in star(v,k,t)),star(u,k,t)


def signed_orbit(u,v,k,t):
    return {(tuple(e*x for x in fold(u,k,t,None,i)),tuple(e*y for y in fold(v,k,t,None,i)))
            for e in (1,-1) for i in range(k)}


def energy(a):
    return sum(x*x for x in a)


def center(a):
    return tuple((x+2)%5-2 for x in a)


A = (1,1,2)
one = (1,)


def slope(f,k,t):
    m = binom(k,t,5)
    s = qmul(times((2,),star(f,k,t,5),5),inverse(f,m,5),k,t,5)
    assert trim(qmul(s,star(s,k,t,5),k,t,5)) == (4,)
    return s


def is_standard(s,k,t):
    # If total energy is 5, both rows are nonzero since s is a unit.
    # Either the first row or its perpendicular partner costs <=2.
    # Translate and negate to normalize one first-row sign to +1.
    assert trim(qmul(s,star(s,k,t,5),k,t,5)) == (4,)
    for i in range(k):
        for e in ((0,) if i==0 else (1,-1)):
            u = one if not i else plus(one,mon(i),None,e)
            v = center(qmul(s,u,k,t,5))
            if energy(u)+energy(v)==5:
                assert trim(norm(u,v,k,t))==(5,)
                return True
    return False


def seed_checks():
    # Irreducibility and root order by modular powers of z.
    assert all(sum(c*pow(i,j,5) for j,c in enumerate(A))%5 for i in range(5))
    assert min(i for i in range(1,25) if rem(mon(i),A,5)==one)==24
    assert common(A,A[::-1],5)==one
    vals = range(-2,3)
    def D(x,y):
        if not (x or y):
            return 0
        return 2 if (x,y) in ((2,1),(3,4)) else 4
    def P(x,y):
        return min(x,5-x) if not y else int(y in (2,3))
    table = {}
    edges = {(x,y):[] for x,y in product(range(5),repeat=2)}
    for x,y in edges:
        for a,b in product(vals,repeat=2):
            if (x+a+b)%5:
                continue
            X,Y = (y+b-2*a)%5, 2*(b-a)%5
            w = a*a+b*b
            edges[x,y].append(((X,Y),a,b,w))
            data = table.setdefault(w,[[],[],[]])
            d,d2 = D(x,y),D(X,Y)
            data[0].append(d+w-d2)
            if not d2 and (d or w):
                data[1].append(d+w)
            if d and d2:
                data[2].append(P(X,Y)+w-P(x,y))
    mins = {w:tuple(min(x,default=None) for x in data) for w,data in sorted(table.items())}
    assert sum(map(len,edges.values()))==125
    assert mins=={0:(0,None,1),1:(1,None,1),2:(0,6,1),4:(2,None,2),
                  5:(3,None,4),8:(4,12,8)}
    print("Seed potential minima for 125 transitions",mins)
    # Count twisted closed paths independently of either potential.
    counts = {(k,t):0 for k in range(1,65) for t in (1,-1)}
    examples = {}
    for q0 in edges:
        paths = {(q0,0):(1,(),())}
        for k in range(1,65):
            nxt = {}
            for (q,c),(n,u,v) in paths.items():
                for r,a,b,w in edges[q]:
                    if c+w<=5:
                        cnt = nxt.get((r,c+w),(0,))[0]
                        nxt[r,c+w] = (cnt+n,u+(a,),v+(b,))
            paths = nxt
            for t in (1,-1):
                last = tuple(t*x%5 for x in q0)
                for cost in range(1,6):
                    item = paths.get((last,cost))
                    if not item:
                        continue
                    n,u,v = item
                    assert cost==5
                    raw = fold(v,k,t,None,-2)
                    assert qmul(raw,A,k,t,5)==qmul(u,times((2,),star(A,k,t,5),5),k,t,5)
                    assert trim(norm(u,raw,k,t))==(5,)
                    counts[k,t] += n
                    examples[k,t] = (u,raw)
    assert all(c==(4*k if k<=5 else 0) for (k,t),c in counts.items())
    for t in (1,-1):
        print("Seed sign",t,"energy-five counts at k=1..5",[counts[k,t] for k in range(1,6)],
              "and 0 at k=6..64. Example k=5",examples[5,t])
        for k in range(1,65):
            if common(A,binom(k,t,5),5)==one:
                assert is_standard(slope(A,k,t),k,t)==(k<=5)
            else:
                assert k%24 == (0 if t==1 else 12)
    checkpoint("Seed exact recurrence and independent slope checks")


def rows(k,budget):
    if not k:
        yield ()
    else:
        for x in range(-2,3):
            if x*x<=budget:
                for y in rows(k-1,budget-x*x):
                    yield (x,)+y


def nine_checks():
    k,t = 9,1
    m = binom(k,t,5)
    # Enumerate all F=1 mod z^3-1 via the 6 free coefficients.
    slopes = {}
    count = 0
    for a in product(range(5),repeat=6):
        f = plus(one,times(a,binom(3,1,5),5),5)
        if common(f,m,5)==one:
            slopes.setdefault(slope(f,k,t),f)
            count += 1
    assert count==15624 and len(slopes)==126
    # Enumerate every first row up to overall sign and translation.
    representatives = {}
    for u in rows(9,5):
        if u in representatives or not any(u):
            continue
        orbit = {tuple(e*x for x in fold(u,k,t,None,i)) for i in range(k) for e in (1,-1)}
        representatives[min(orbit)] = len(orbit)
    assert sum(representatives.values())==sum(1 for u in rows(9,5) if any(u))
    std = 0
    recovered = {}
    witnesses = {True:None,False:None}
    classes = {}
    for s,f in slopes.items():
        counts = 0
        assert trim(fold(s,3,1,5))==(2,)
        for u,num in representatives.items():
            v = center(qmul(u,s,k,t,5))
            if energy(u)+energy(v)!=5:
                continue
            counts += num
            assert trim(norm(u,v,k,t))==(5,)
            pu,pv = polar(u,v,k,t)
            assert qmul(pu,s,k,t,5)==fold(pv,k,t,5)
            assert recovered.setdefault((u,v),s)==s
            assert len(signed_orbit(u,v,k,t)|signed_orbit(pu,pv,k,t))==36
            pair = tuple(sorted((energy(u),energy(v))))
            assert pair in ((1,4),(2,3))
            if pair==(1,4):
                assert max(map(abs,u+v))==2
            else:
                assert max(map(abs,u+v))==1
            classes.setdefault(pair,set()).add(s)
        assert counts in (0,36)
        assert is_standard(s,k,t)==bool(counts)
        std += bool(counts)
        witnesses[bool(counts)] = f
    print("m=9 units",count,"slopes",len(slopes),"standard",std,"nonstandard",126-std,
          "classes",{p:len(v) for p,v in classes.items()},"first-row orbits",len(representatives))
    print("m=9 examples F indexed by standardness",witnesses)
    assert 0<std<=81 and witnesses[False] and witnesses[True]
    for m0,base,e in ((27,5,9),(49,4,21),(25,5,10)):
        assert base**e > 3*m0**4 >= (32*comb(2*m0,5)+4*(2*m0)*(2*m0-1))/(4*m0)
        assert base**(e/m0)>(1+1/m0)**4
    checkpoint("Exhaustive ninth-period slope check and count endpoints")
    return witnesses[False]

def divisors(k):
    return [d for d in range(1,k+1) if k%d==0]


def prime_base(n):
    d = min(i for i in divisors(n) if i>1)
    v = n
    while v%d==0:
        v //= d
    return d if v==1 else None


def cyclotomic(r,p):
    f = binom(r,1,p)
    for d in divisors(r)[:-1]:
        f = exact(f,cyclotomic(d,p),p)
    return f


def is_prime_power_example(q,k):
    assert prime_base(k)==q and k>q and q%2==1
    h = k//q
    P = tuple(int(i%h==0) for i in range(k))
    assert trim(qmul(P,P,k,1,5))==times(P,(q,),5)
    if q!=5:
        E = times(P,(pow(q,-1,5),),5)
        assert trim(star(E,k,1,5))==trim(E)
        assert trim(qmul(E,E,k,1,5))==trim(E)
        F = plus(E,times(mon(1),plus(one,E,5,-1),5),5)
        expected = fold(times((2,),plus(E,fold(plus(one,E,5,-1),k,1,5,-2),5),5),k,1,5)
        assert trim(qmul(F,star(F,k,1,5),k,1,5))==one
    else:
        X = plus(fold(P,k,1,5,1),fold(P,k,1,5,-1),5,-1)
        assert trim(star(X,k,1,5))==times(X,(4,),5)
        assert not any(qmul(X,X,k,1,5))
        F = plus(one,X,5)
        expected = fold(plus((2,),X,5),k,1,5)
    assert all(trim(fold(F,d,1,5))==one for d in divisors(k)[:-1])
    s = slope(F,k,1)
    assert s==expected
    for j in range(q):
        u = one if not j else plus(one,mon(j*h),5)
        v = center(qmul(s,u,k,1,5))
        if q!=5:
            assert all(v[i] for i in range(0,k,h))
            assert sum(bool(v[i]) for i in range(h-2,k,h))>=q-sum(map(bool,u))
        else:
            assert all(v[i] for i in range(k) if i%h in (1,h-1))
        assert energy(u)+energy(v)>5
    assert not is_standard(s,k,1)
    return F


def prime_power_checks():
    for n in (9,27,81,25,125,49,121,169):
        F = is_prime_power_example(prime_base(n),n)
        s = slope(F,n,1)
        q,h = prime_base(n),n//prime_base(n)
        print("Prime power",n,"nonzero sites in slope",sum(map(bool,s)),
              "min sites for 1+z^(jh)",min(sum(map(bool,qmul(s,plus(one,mon(j*h),5),n,1,5))) for j in range(1,q)))
    for q,energies in ((3,[19,13]),(5,[59,53,48])):
        k = q*q
        F = plus((1,4),mon(q+1),5)
        s = slope(F,k,1)
        assert trim(fold(F,q,1,5))==one
        assert not is_standard(s,k,1)
        observed = [energy(center(s))]+[energy(center(qmul(s,plus(one,mon(q*j),5),k,1,5))) for j in range(1,(q+1)//2)]
        assert observed==energies
    checkpoint("Prime-power constructions, including nilpotent cases")


def odd_exception(k):
    assert k>=7 and k%2
    q = prime_base(k)
    if q==k:
        F = times((4,),A,5)
    elif q:
        F = is_prime_power_example(q,k)
    else:
        r = k
        while r%5==0:
            r //= 5
        e = k//r
        phi = cyclotomic(r,5)
        new = power(phi,e,5)
        other = exact(binom(k,1,5),new,5)
        for i in (0,1):
            f = mon(1) if e==1 else plus(one,times(mon(i),power(phi,e-1,5),5),5)
            F = merge(one,other,f,new,5)[0]
            if trim(star(F,k,1,5))!=trim(F):
                break
        else:
            raise AssertionError(k)
    assert all(trim(fold(F,d,1,5))==one for d in divisors(k)[:-1])
    assert not is_standard(slope(F,k,1),k,1)
    return F


def negative_exception(k):
    r = k
    while not r%2:
        r //= 2
    if r==1:
        F = A
    elif r in (3,5):
        G = times(A,(2,2),5)
        t = k//(2*r)
        F = tuple(G[i//t] if not i%t else 0 for i in range(len(G)*t))
    else:
        G = odd_exception(r)
        t = k//r
        F = tuple(((-1)**(i//t)*G[i//t])%5 if not i%t else 0 for i in range(len(G)*t))
    assert all(trim(fold(F,d,-1,5))==one for d in divisors(k)[:-1] if (k//d)%2==1)
    assert not is_standard(slope(F,k,-1),k,-1)
    return trim(F)


def crt_checks():
    # Include earlier powers of 5, positive 16 excluded, negative 16 included.
    O = {1,3,5,9,11}
    N = {1,2,3,4,5,6,7,10,16}
    b = 33
    ps = [(k,t) for k in range(1,b+1) for t in (1,-1) if t==-1 or k%2==1]
    def B(l):
        return binom(l,1,5) if l%2 else binom(l//2,-1,5)
    L = [k if t==1 else 2*k for k,t in ps]
    good = O | {2*j for j in N}
    failures = [x for x in L if x not in good and
                all(d in good for d in divisors(x)[:-1] if (x//d)%2)]
    f,m = (),one
    prescriptions = {}
    for x in sorted(good)+failures:
        local = one if x in good else (odd_exception(x) if x%2 else negative_exception(x//2))
        for y,earlier in prescriptions.items():
            c = common(B(x),B(y),5)
            g = gcd(x,y)
            assert c==(B(g) if (x//g)%2 and (y//g)%2 else one)
            if c!=one:
                assert rem(local,c,5)==rem(earlier,c,5)==one
        prescriptions[x] = local
        f,m = merge(f,m,local,B(x),5)
    # Fill any prime factors not yet constrained with a unit.
    D = one
    for j in range(1,b+1):
        for t in (1,-1):
            M = binom(j,t,5)
            D = times(D,exact(M,common(M,D,5),5),5)
    rest = D
    while (c:=common(rest,m,5))!=one:
        rest = exact(rest,c,5)
    f,m = merge(f,m,one,rest,5)
    assert common(f,D,5)==one
    assert all(rem(plus(f,y,5,-1),B(x),5)==() for x,y in prescriptions.items())
    def upper(k):
        while not k%2:
            k //= 2
            if k not in N:
                return False
        return k in O
    sets = {1:set(),-1:set()}
    for k in range(1,b+1):
        for t in (1,-1):
            ok = is_standard(slope(f,k,t),k,t)
            if ok:
                sets[t].add(k)
            assert ok==(upper(k) if t==1 else k in N)
    assert 16 in sets[-1] and 16 not in sets[1]
    assert 9 not in sets[-1] and 9 in sets[1]
    assert 12 in sets[1] and 18 not in sets[1] and 20 in sets[1]
    print("Signed finite CRT through",b,"M degree",len(D)-1,"F degree",len(f)-1,
          "minimal failing labels",failures)
    print("S+ sample",sorted(sets[1]),"S- sample",sorted(sets[-1]))
    for k in (15,21,33,45,55,75):
        odd_exception(k)
    for k in (6,8,10,12,14,18,20,24,30,36,40,50,64,75):
        negative_exception(k)
    checkpoint("Signed CRT and lifting through odd and even characteristic multiples")

def binary_rotation(F,k):
    f = fold(F,k,1,2)
    g = star(F,k,1,2)
    return any(fold(f,k,1,2,j)==g for j in range(k))


def binary_exception(k):
    r = k
    while r%2==0:
        r //= 2
    e = k//r
    M = binom(k,1,2)
    phi = cyclotomic(r,2)
    component = power(phi,e,2)
    old = exact(M,component,2)
    if r==1:
        F = plus(one,power((1,1),k-3,2),2)
    elif e>1:
        for j in (0,1):
            a = plus(one,times(mon(j),power(phi,e-1,2),2),2)
            F = merge(one,old,a,component,2)[0]
            if trim(star(F,k,1,2))!=trim(F):
                break
    elif prime_base(k)!=k:
        F = merge(one,old,mon(1),component,2)[0]
    elif k==7:
        p = (1,1,0,1)
        assert times(p,p[::-1],2)==phi
        F = merge(one,exact(M,p,2),(),p,2)[0]
    elif k==17:
        p = (1,0,0,1,1,1,0,0,1)
        a = exact(phi,p,2)
        assert p==p[::-1] and a==a[::-1] and p!=a
        F = merge(one,exact(M,p,2),mon(1),p,2)[0]
    else:
        assert k in (11,13,19)
        assert min(t for t in range(1,k) if pow(2,t,k)==1)==k-1
        F = (1,1,0,1)
    assert common(common(F,F[::-1],2),M,2)==one
    assert all(trim(fold(F,d,1,2))==one for d in divisors(k)[:-1])
    assert not binary_rotation(F,k)
    return F


def binary_checks():
    powers = (6,7,8,9,10,11,12,13,15,16,17,18,19,20,21,24,25,27,32,36,56,64)
    for k in powers:
        F = binary_exception(k)
        for t in (-1,1):
            assert fold(F,k,t,2)==fold(F,k,1,2)
    S = {1,2,3,4,5,6,8,9,11,12,16}
    b = 20
    excluded = [k for k in range(1,b+1) if k not in S and all(d in S for d in divisors(k)[:-1])]
    F,M = (),one
    for k in sorted(S)+excluded:
        F,M = merge(F,M,one if k in S else binary_exception(k),binom(k,1,2),2)
    assert {k for k in range(1,b+1) if binary_rotation(F,k)}==S
    # Raw F may lose information when F,F* have a common zero.
    k = 6
    G = (1,1,0,1)
    A0 = binom(k,1,2)
    bad = times(A0,G,2)
    assert common(bad,bad[::-1],2)==A0
    assert binary_rotation(bad,k) and not binary_rotation(G,k)
    # All geometric sample points see F(1)=1 here, yet the signs fail.
    assert trim(fold(binary_exception(8),1,1,2))==one
    print("Binary minimal exceptions",powers,"simultaneous S through",b,sorted(S),
          "and degenerate raw-equation false positive at k=6")
    checkpoint("Characteristic-two tests")


def rank(cols,p):
    pivots = {}
    for v in cols:
        v = list(v)
        for i,c in enumerate(v):
            if not c:
                continue
            if i in pivots:
                for j,x in enumerate(pivots[i],i):
                    v[j] = (v[j]-c*x)%p
            else:
                s = pow(c,-1,p)
                pivots[i] = [(x*s)%p for x in v[i:]]
                break
    return len(pivots)


def tail_checks():
    b,l = 6,23
    total = 0
    rows_summary = []
    for p in (2,5):
        M = one
        for j in range(1,b+1):
            for t in (-1,1):
                g = binom(j,t,p)
                M = times(M,exact(g,common(M,g,p),p),p)
        D = l+len(M)-1
        lam = 1 if p==2 else 2
        for k in ((7,8,12,14,16,24,28,31,32,64,128) if p==2 else (7,8,9,10,15,20,25,35,50,75,125)):
            r = k
            while not r%p:
                r //= p
            e = k//r
            for t in (-1,1):
                if p==5 and t==1 and k%2==0:
                    continue
                order = 2*r if p==5 and t==-1 else r
                A0 = binom(k,t,p)
                phi = cyclotomic(order,p)
                cn = common(A0,M,p)
                assert k<=10*D and exact(A0,phi,p)
                # Exact multiplicity of primitive roots in M.
                mult = 0
                g = cn
                while not rem(g,phi,p):
                    mult += 1
                    g = exact(g,phi,p)
                assert common(g,phi,p)==one and mult<=e//p
                vs = [one]
                if p==2 and r==7:
                    vs.append((1,1,0,1))
                if p==5 and r==2 and t==-1:
                    vs.append((3,1))
                if p==2 and r==31:
                    small = [a+(1,) for a in product((0,1),repeat=5) if not rem(phi,a+(1,),2)]
                    assert len(small)==6
                    vv = one
                    for s in small[:4]:
                        vv = times(vv,s,2)
                    vs.append(vv)
                for v in vs:
                    covered = len(phi)-len(common(v,phi,p))
                    assert 4*covered>=len(phi)-1
                    c = k+1-len(common(A0,times(times(binom(2,1,p),v,p),M,p),p))
                    assert c>=e*covered/2-2
                    assert c>=sqrt(k)/(8*sqrt(2))-2
                    for u in ((),one,v,(1,1)):
                        cols = []
                        for j in range(l):
                            f = fold(M,k,t,p,j)
                            left = qmul(v,f,k,t,p)
                            right = qmul(u,star(f,k,t,p),k,t,p)
                            cols.append(fold(plus(left,right,p,-lam),k,t,p))
                        R = rank(cols,p)
                        assert 2*R>=min(l,c)-1
                        assert R+1.5>=sqrt(k)/(16*sqrt(2))
                        if not u:
                            assert R==min(l,k+1-len(common(A0,times(v,M,p),p)))
                        total += 1
                    if k in (8,10,25,31,125) and t==-1:
                        rows_summary.append((p,k,mult,covered,c))
    print("Tail rank cases",total,"sample (p,k,old multiplicity,covered primitive roots,c)",rows_summary)
    # Extending the p=5 tail estimate to even positive periods fails.
    k,b = 2048,1024
    assert times(binom(b,1,5),binom(b,-1,5),5)==binom(k,1,5)
    assert 1.5-sqrt(k)/(16*sqrt(2))<0
    # F0=1 forces vF=2uF* with u=1,v=2 for every candidate F mod M.
    print("Excluded positive-even tail, b=1024 and k=2048 gives probability 1 versus proposed 5^(-1/2)")
    checkpoint("Kernel and multiplicity tests")


def sign_checks():
    X,Y = (1,1,1,-1),(1,1,-1,1)
    for x,y,d,u,v in [(X,Y,2,one,mon(2)),(X+Y,X+tuple(-a for a in Y),4,(1,0,-1),plus(mon(4),mon(6),None))]:
        n = len(x)
        C = tuple((a+b)//2 for a,b in zip(x,y))
        E = tuple((a-b)//2 for a,b in zip(x,y))
        assert C[0]==1 and n==2*d
        assert trim(norm(x,y,2*n+1,1))==(2*n,)
        assert not plus(times(C,v,d),times(E,u,d),d,-1)
        w = max(len(u),len(v))
        a,b = tuple(-i for i in v[::-1]), (0,)*(w-len(u))+u[::-1]
        assert not plus(times(C,b,d),times(E,a,d),d,-1)
        assert plus(times(u,b,None),times(a,v,None),None,-1)==times((d,),mon(w-1),None)
        for t in (-1,1):
            for k in range(1,8):
                U,V = fold(u,k,t),fold(v,k,t)
                P,Q = polar(U,V,k,t)
                assert trim(norm(U,V,k,t))==(d,) and trim(norm(P,Q,k,t))==(d,)
                assert not any(fold(plus(times(star(U,k,t),P,None),times(star(V,k,t),Q,None),None),k,t))
            # At k=1 the naively folded determinant congruence is too large.
            u0,v0,a0,b0 = [fold(w,1,t)[0] for w in (u,v,a,b)]
            c,e = fold(C,1,t)[0],fold(E,1,t)[0]
            raw = {(i,j) for i,j in product(range(d),repeat=2) if (c*j-e*i)%d==0}
            image = {((u0*i+a0*j)%d,(v0*i+b0*j)%d) for i,j in product(range(d),repeat=2)}
            assert len(image)==d and image<raw
            print("Actual Golay",n,"d",d,"k=1 sign",t,"raw size",len(raw),
                  "true image size",len(image),"false witness",min(raw-image))
    # Integral global U and H=U^dagger U with determinant one.
    # U = [[1,1+z],[z,1+z+z^2]], w=U^{-1}e1+(z^k-t)(1,z).
    for t in (-1,1):
        for k in range(1,12):
            A0 = (-t,)+(0,)*(k-1)+(1,)
            u = plus((1,1,1),A0,None)
            v = plus((0,-1),times(A0,mon(1),None),None)
            x = plus(u,times((1,1),v,None),None)
            y = plus(times(mon(1),u,None),times((1,1,1),v,None),None)
            assert trim(fold(x,k,t))==one and not any(fold(y,k,t))
            assert trim(norm(x,y,k,t))==one
    # Dropping integrality before folding admits nonconstant folded norm of CT 1.
    k = 5
    for t in (-1,1):
        seq = tuple(t**i for i in range(k))
        numerator = times(seq,seq[::-1],None)
        assert any(x%k for x in numerator)
        assert fold(numerator,k,t,None,1-k)==tuple(k*x for x in seq)
    checkpoint("True signed images, ordinary lifts and failed weakenings")


def get_pair(n):
    seen = {}
    for a in product((1,-1),repeat=n-1):
        x = (1,)+a
        tail = tuple(sum(a*b for a,b in zip(x,x[t:])) for t in range(1,n))
        if tuple(-a for a in tail) in seen:
            return x,seen[tuple(-a for a in tail)]
        seen[tail] = x
    raise AssertionError("No normalized pair")


def sign_five():
    x,y = get_pair(10)
    for u0,v0 in ((x,y),(x+y,x+tuple(-j for j in y))):
        n = len(u0)
        assert n%10==0 and trim(norm(u0,v0,2*n+1,1))==(2*n,)
        C = tuple(((a+b)//2)%5 for a,b in zip(u0,v0))
        E = tuple(((a-b)//2)%5 for a,b in zip(u0,v0))
        d = common(C,E,5)
        f,g = exact(C,d,5),exact(E,d,5)
        print("Sign pair n",n,"X",u0,"Y",v0,"gcd mod 5",d)
        assert C[0]==1 and common(f,g,5)==one
        for t in (-1,1):
            sizes = []
            for k in range(1,6):
                costs = [[] for i in range(6)]
                for row in rows(k,5):
                    costs[energy(row)].append(row)
                image,raw = set(),set()
                for i in range(6):
                    for u,v in product(costs[i],costs[5-i]):
                        if qmul(C,v,k,t,5)==qmul(E,u,k,t,5):
                            raw.add((u,v))
                            if qmul(f,v,k,t,5)==qmul(g,u,k,t,5):
                                image.add((u,v))
                assert len(image)==4*k
                for u,v in image:
                    assert trim(norm(u,v,k,t))==(5,)
                    assert polar(u,v,k,t) in image
                sizes.append((len(image),len(raw)))
            print(" twist",t,"(image, raw) energy-five counts for k=1..5",sizes)
    checkpoint("Length 10 and 20 sign rows, modulus 5")


def binary_full():
    S = {1,2,3,4,5,6,8,9,11,12,16}
    b = 20
    excluded = [k for k in range(1,b+1) if k not in S and all(d in S for d in divisors(k)[:-1])]
    F,M = (),one
    for k in sorted(S)+excluded:
        F,M = merge(F,M,one if k in S else binary_exception(k),binom(k,1,2),2)
    for j in range(4):
        P = plus(F,times(M,mon(j),2),2)
        while not P[0]:
            P = P[1:]
        f = exact(P,common(P,P[::-1],2),2)
        assert f[0]==1 and common(f,f[::-1],2)==one
        D = len(f)-1
        actual = set()
        for k in range(1,2*D+1):
            a = bytes(fold(f,k,1,2))
            if bytes(star(f,k,1,2)) in a+a:
                actual.add(k)
        if actual==S:
            print("Primitive binary example, degree",D,"support",tuple(i for i,c in enumerate(f) if c))
            print("Checked through 2D =",2*D,"standard periods",sorted(actual))
            assert all(binary_rotation(f,k)==(k in S) for k in range(1,2*D+1))
            break
    else:
        raise AssertionError("No exact binary example in trials")
    checkpoint("Cyclic and negacyclic full-period example")


if __name__=="__main__":
    seed_checks()
    nine_checks()
    prime_power_checks()
    crt_checks()
    binary_checks()
    tail_checks()
    sign_checks()
    sign_five()
    binary_full()
    checkpoint("ALL CHECKS PASSED")
