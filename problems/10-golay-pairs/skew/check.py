"""Small-case skew-row checks. The binary test covers both reflection signs. Python 3.9+."""
from collections import Counter, defaultdict
from itertools import product
from math import gcd, isqrt


def lag(row):
    """All positive lags of a finite, zero-extended row."""
    return tuple(sum(a*b for a,b in zip(row, row[d:])) for d in range(1, len(row)))


def neg(seq):
    return tuple(-v for v in seq)


def weight(*rows):
    return sum(v*v for row in rows for v in row)


def skew_free(row):
    nz = [j for j,x in enumerate(row) if x]
    if not nz:
        return True
    lo, hi = nz[0], nz[-1]
    return all(row[j] == -row[lo+hi-j] for j in range(lo, (lo+hi+1)//2))


def ternary(shape):
    """Enumerate all rows modulo sign and per-row translation in an integer box."""
    points = list(product(*(range(n) for n in shape)))
    dims = range(len(shape))
    zero = (0,)*len(shape)
    def minus(x,y):
        return tuple(v-w for v,w in zip(x,y))

    # Each positive (lexicographic) displacement is a separate lag.
    terms = defaultdict(list)
    for j,y in enumerate(points):
        for i,x in enumerate(points[:j]):
            terms[minus(y,x)].append((i,j))
    def corr(row):
        return tuple(sum(row[i]*row[j] for i,j in pairs) for pairs in terms.values())

    def rows():
        yield (0,)*len(points), {}
        for start,point in enumerate(points):
            if len(shape) == 1 and start > 0:
                break
            for tail in product((-1,0,1), repeat=len(points)-1-start):
                row = (0,)*start + (1,) + tail
                support = {p:v for p,v in zip(points,row) if v}
                if all(min(p[k] for p in support)==0 for k in dims):
                    yield row, support

    index = defaultdict(list)
    for row, f in rows():
        if not f:
            index[corr(row)].append((f,None))
            continue
        # Reflection reverses lex order, so the two extreme sites determine t.
        t = tuple(a+b for a,b in zip(min(f),max(f)))
        if all(p==minus(t,p) or f.get(minus(t,p),0)==-x for p,x in f.items()):
            fixed = next((p for p in f if p==minus(t,p)),None)
            index[corr(row)].append((f,fixed))
    histogram, total = Counter(), 0
    for row,g in rows():
        total += 1
        for f, fixed in index.get(neg(corr(row)), ()):
            w = len(f)+len(g)
            histogram[w] += 1
            remainder = {p:x for p,x in f.items() if p!=fixed}
            if not remainder:
                assert len(g)<=1 and w<=2
                continue
            assert len(remainder)==len(g)==2
            assert set(remainder.values())=={-1,1} and set(g.values())=={1}
            assert minus(max(g),min(g))==minus(max(remainder),min(remainder))
            assert w == (4 if fixed is None else 5)
            if fixed is not None:
                assert minus(max(remainder),fixed)==minus(fixed,min(remainder))
    assert histogram[4]>0 and (shape[-1]==2 or histogram[5]>0)
    print("ternary",shape,"rows",total,"matches by weight",dict(sorted(histogram.items())))


def factors(f,g):
    """Enumerate all h after doubling, using no polynomial gcd or factoring."""
    # The first occupied site of g is 0 and g[0]>0. Normalize h to start at
    # 0 with its first coefficient strictly right of and on/above the axes.
    # The extreme coefficients of h*conjugate(h) are sums of two squares.
    d, m = len(g)-1, abs(sum(g))
    target_f = tuple(f[k//2] if k%2==0 else 0 for k in range(2*d+1))
    target_g = tuple(g[k//2] if k%2==0 else 0 for k in range(2*d+1))
    grid = range(-isqrt(m),isqrt(m)+1)
    letters = [(a,b,a*a+b*b) for a,b in product(grid,repeat=2) if a*a+b*b<=m]

    def all_h(i, left, prefix):
        if i>d:
            if left==0:
                yield prefix
            return
        for a,b,c in letters:
            if c>left or (i==0 and (a<=0 or b<0 or c!=g[0])) or (i==d and c!=g[-1]):
                continue
            yield from all_h(i+1,left-c,prefix+[(a,b)])

    count = 0
    for h in all_h(0,m,[]):
        a,b = zip(*h)
        if lag(a)!=neg(lag(b)):
            continue
        lhs, rhs = [0]*(2*d+1), [0]*(2*d+1)
        for i,(x,y) in enumerate(h):
            for j,(u,v) in enumerate(h):
                lhs[d+i-j] += y*u-x*v
                rhs[i+j] += x*u+y*v
        if tuple(lhs)==target_f and tuple(rhs)==target_g:
            count += 1
    return count


def integral(n,c):
    """Skew f and arbitrary primitive g in a box of width n and height c."""
    levels = range(-c,c+1)
    refs = defaultdict(list)
    refs[(0,)*(n-1)].append((0,))
    for w in range(2,n+1):
        for head in product(levels, repeat=w//2):
            if head[0]>0:
                f = head + (0,)*(w%2) + neg(head[::-1])
                refs[lag(f+(0,)*(n-w))].append(f)
    histogram, total = Counter(), 0
    for first in range(1,c+1):
        for tail in product(levels, repeat=n-1):
            g = (first,)+tail
            if gcd(*g)!=1:
                continue
            total += 1
            for f in refs.get(neg(lag(g)), ()):
                while g[-1]==0:
                    g = g[:-1]
                assert len(f)==len(g)
                m = abs(sum(g))
                assert m>0 and weight(f,g)==m*m
                assert sum(bool(x) for x in f+g)<=(3*m*m+2*m)//4
                assert factors(f,g)==1, (f,g)
                histogram[m]+=1
    print("integral",n,c,"primitive g rows",total,"matches by m",dict(sorted(histogram.items())))


def rank_deficient(x,y,s,t,sign):
    """A nonzero real solution of the off-centre equations exists iff rank < 2."""
    n = len(x)
    def vector(j):
        return (x[j] if 0<=j<n else 0, y[j-s] if s<=j<s+n else 0)
    pivot = None
    for j in range(n+s):
        if 2*j==t:
            continue
        a,b = vector(j)
        c,d = vector(t-j)
        a,b = a+sign*c,b+sign*d
        if a or b:
            if pivot is None:
                pivot = (a,b)
            elif pivot[0]*b!=pivot[1]*a:
                return False
    return True


def quarters(x,y):
    u = tuple((a-b)//2 for a,b in zip(x,y[::-1]))
    v = tuple((a+b)//2 for a,b in zip(y,x[::-1]))
    assert all(abs(a)==abs(b) for a,b in zip(u,v))
    assert lag(u)==neg(lag(v)) and weight(u,v)==len(x)
    a = tuple((p+q)//2 for p,q in zip(u,v))
    b = tuple((p-q)//2 for p,q in zip(u,v))
    assert all(p*q==0 and abs(p)+abs(q)<=1 for p,q in zip(a,b))
    assert lag(a)==neg(lag(b)) and 2*weight(a,b)==len(x)
    return a,b


def binary(n):
    """All ordered pairs modulo row signs. Reversals are in the same search."""
    index = defaultdict(list)
    for tail in product((-1,1), repeat=n-1):
        x = (1,)+tail
        index[lag(x)].append(x)
    pairs, free, free_quarters, systems = 0, 0, 0, 0
    for key, xs in index.items():
        for x, y in product(xs,index.get(neg(key),())):
            pairs += 1
            assert all(x[j]*y[j]==-x[-1-j]*y[-1-j] for j in range(n))
            # Exchanging rows covers negative shifts. For s>=n with both
            # multipliers nonzero the two disjoint blocks must reflect onto
            # one another, exactly the s=n system. A zero multiplier is
            # independent of shift. Scan every possible twice-centre.
            for s in range(n+1):
                for t in range(2*(n+s)-1):
                    for sign in (1,-1):
                        systems += 1
                        if rank_deficient(x,y,s,t,sign):
                            free += 1
                            assert n<=4,(x,y,s,t,sign)
            # A simultaneous sign change is immaterial. Include relative signs.
            for yy in (y,neg(y)):
                a,b = quarters(x,yy)
                if skew_free(a) or skew_free(b):
                    free_quarters += 1
                    assert n<=10,(x,yy,a,b)
    if n==4:
        assert free>0
    print("binary",n,"pairs",pairs,"rank systems",systems,"deficient",free,
          "signed pairs admitting a skew-away quarter",free_quarters)


def examples():
    # Nonzero shift u=2 in the factorization, F=z-1 and G=z+z^2.
    assert lag((-1,1,0))==neg(lag((0,1,1)))
    # Independent translations in the free-centre classification.
    assert lag((1,1,-1,0,0,0))==neg(lag((0,0,0,1,0,1)))
    # Removing the content hypothesis can prevent any factorization.
    assert lag((3,-3))==neg(lag((3,3))) and factors((3,-3),(3,3))==0
    # The stated length-four example and a sharp length-ten example.
    x,y = (1,1,1,-1),(1,1,-1,1)
    assert lag(x)==neg(lag(y)) and tuple(a-b for a,b in zip(x,y))==(0,0,2,-2)
    x = (1,-1,-1,-1,1,-1,1,-1,-1,1)
    y = (1,-1,-1,-1,-1,-1,-1,1,1,-1)
    assert lag(x)==neg(lag(y))==(-3,0,-1,0,1,2,-1,-2,1)
    a,b = quarters(x,y)
    assert a==(1,-1,-1,0,0,0,0,0,0,0)
    assert b==(0,0,0,0,1,0,1,0,0,0)
    assert skew_free(a)
    print("sharp quarter example",x,y,a,b)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    for shape in ((11,),(3,3),(2,2,2)):
        ternary(shape)
    integral(5,5)
    examples()
    for n in range(2,17):
        binary(n)
    print("All checks passed.")
