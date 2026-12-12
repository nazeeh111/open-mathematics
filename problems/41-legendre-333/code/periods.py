"""Order-nine projection screen. All field calculations are exact.

eta_i is the sum of zeta_37^x for x in 2^i <16>, i modulo 4.
Represent a value as sum (a_i + b_i omega) eta_i using two blocks of four.
"""
from itertools import product
from functools import cache

O = tuple(tuple(pow(2, i+4*j, 37) for j in range(9)) for i in range(4))
I = (-1,)*4 + (0,)*4
ZERO = (0,)*8
A = (-3, -1, 1, 3)
C = tuple(row for row in product(A, repeat=4) if sum(row) == 0)
TAB = tuple((i, j, tuple(sum((z[0]-x) % 37 in b for x in a) -
                         sum(-x % 37 in b for x in a) for z in O))
            for i, a in enumerate(O) for j, b in enumerate(O))


def add(x,y):
    return tuple(a+b for a,b in zip(x,y))


def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))


def times(k,x):
    return tuple(k*a for a in x)


def rot(x,t):
    return tuple(x[i//4*4+(i-t)%4] for i in range(8))


def star(x):
    return rot(sub(x[:4],x[4:])+times(-1,x[4:]),2)


def mul(a,b):
    p = [0]*8
    for i,j,r in TAB:
        u = a[i]*b[j]-a[i+4]*b[j+4]
        v = a[i]*b[j+4]+a[i+4]*b[j]-a[i+4]*b[j+4]
        for k in range(4):
            p[k] += u*r[k]
            p[k+4] += v*r[k]
    return tuple(p)


def target(x):
    return sub(times(167,I),mul(x,star(x)))


def integer(x):
    assert x == times(-x[0],I)
    return -x[0]


@cache
def positive_norm(t,d):
    """Product over the d real embeddings, or zero if any is nonpositive."""
    assert star(t) == t and rot(t,d) == t
    coeff = [I]
    for k in range(d):
        x = rot(t,k)
        coeff = [add(u,v) for u,v in zip(coeff+[ZERO],[ZERO]+[mul(y,x) for y in coeff])]
    values = [integer(u) for u in coeff]
    return values[-1] if min(values)>0 else 0


def primes(n):
    prime = bytearray([1])*(n+1)
    for i in range(2,n+1):
        if prime[i]:
            yield i
            for j in range(i*i,n+1,i):
                prime[j]=0


PRIMES = list(primes(28000))


@cache
def factors(n):
    assert 0 < n <= 167**4
    out = []
    for p in PRIMES:
        if p*p>n:
            break
        if n%p == 0:
            e=0
            while n%p==0:
                n//=p
                e+=1
            out.append((p,e))
    if n>1:
        out.append((n,1))
    return tuple(out)


@cache
def order(p):
    return next(k for k in range(1,37) if pow(p,k,37)==1)


@cache
def force(n,mixed):
    """0 = impossible norm. Otherwise order of a forced ideal stabilizer.
    For unramified primes use residue degree in the real period field.
    An odd sum of valuations above a self-conjugate prime is impossible.
    """
    if not n:
        return 0
    assert n%37
    h=9
    for p,e in factors(n):
        if p==3:
            continue  # its decomposition group contains the order-nine group
        d=order(p)
        if mixed:
            real = d%4==2 and p%3==2
            f = next(i for i in range(1,5) if
                     (pow(p,i,3)==1 and pow(p,i,37) in O[0]) or
                     (pow(p,i,3)==2 and pow(p,i,37) in O[2]))
        else:
            real = d%2==0
            f = 1 if pow(p,18,37)==1 else 2
        assert e%f==0
        if real:
            if (e//f)%2:
                return 0
        elif d%9:
            h=min(h,3 if d%3==0 else 1)
    return h


@cache
def candidates37():
    out={}
    for m in product(range(-7,8,2),repeat=4):
        if sum(m) or sum(x*x for x in m)>68:
            continue
        b=tuple((x-1)//2 for x in m)+(0,)*4
        t=mul(b,star(b))
        out.setdefault(t,[]).append(m*3)
    return out


def evaluate(a):
    # a lists the three rows of four nonzero-orbit entries, row by row.
    m=tuple(sum(a[i::4]) for i in range(4))
    q=target(tuple((x-1)//2 for x in m)+(0,)*4)
    z=tuple((a[i]-a[8+i%4]-(4 if i<4 else 0))//2 for i in range(8))
    return q,target(z)


def orbit(a):
    for i in range(4):
        b=tuple(a[j//4*4+(j+i)%4] for j in range(12))
        yield b
        # Negate t on both rows. Restore B's ordered totals, if needed,
        # by a translation and simultaneous reversal of both its coordinates.
        yield b[:4]+b[8:]+b[4:]


def cases():
    out={}
    counts=[0]*7
    for u,v,w in product(C,repeat=3):
        a=u+v+w
        counts[0]+=1
        # Full reversal and simultaneous decimation by 2 in the 37-coordinate.
        if a!=min(orbit(a)):
            continue
        counts[1]+=1
        q,t=evaluate(a)
        vq=positive_norm(q,2)
        if not vq:
            continue
        vt=positive_norm(t,4)
        if not vt:
            continue
        counts[2]+=1
        d=force(vq,False)
        h=force(vt,True)
        if not d or not h:
            continue
        counts[3]+=1
        assert d in (3,9)
        if h==9:
            continue
        counts[4]+=1
        if d==9 and q not in candidates37():
            continue
        if d==3:
            assert vq==24797
        counts[5]+=1
        key=min((rot(q,i),rot(t,i)) for i in range(4))
        out.setdefault(key,a)
    counts[6]=len(out)
    return counts,sorted(out.values())


def print_cases():
    counts,rows=cases()
    print("counts",*counts)
    for i,a in enumerate(rows):
        q,t=evaluate(a)
        vq=positive_norm(q,2)
        vt=positive_norm(t,4)
        print(i,*a,"|",vq,vt,"|",force(vq,False),force(vt,True),"|",
              *[str(p)+"^"+str(e) for p,e in factors(vt)])


if __name__=="__main__":
    print_cases()
