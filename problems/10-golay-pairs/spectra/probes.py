"""Small exact probes of the signed and cosine classifications. Python 3."""
from itertools import product, combinations

if not __debug__:
    raise RuntimeError('Use Python with assertions enabled')


def grid(n, d=64):
    """T_1(p/d),...,T_n(p/d), scaled by d^n, via a common-denominator recurrence."""
    for p in range(-d,d+1):
        v = [d**n, p*d**(n-1)]
        while len(v) <= n:
            v.append(2*p*v[-1]//d - v[-2])
        yield tuple(v[1:])


def listed(n):
    """Generate the one-variable list, including zero interior coefficients."""
    def row(*entries):
        c = [0]*n
        for i,a in entries:
            c[i-1] += a
        return tuple(c)

    yield row()
    for k in range(1,n+1):
        for e in (-1,1):
            yield row((k,e))
            if k%2 == 0:
                yield row((k//2,e),(k,1))
            for s in (-1,1):
                for t in range(1,k):
                    yield row((t,e),(k-t,e*s),(k,s))


def signed(n):
    scale = 64**n
    tests = list(grid(n))
    allowed = set(listed(n))
    survivors = {c for c in product(range(-3,4),repeat=n)
                 if all(3*scale + 2*sum(x*y for x,y in zip(c,t)) >= 0 for t in tests)}
    print('signed spectra', n, 'tested', 7**n, 'survived', len(survivors),
          'listed',len(allowed), 'symmetric difference',sorted(allowed ^ survivors)[:10])
    assert allowed == survivors


def folds(n):
    count = 0
    for c in set(listed(n)):
        pos = [i for i,x in enumerate(c,1) if x]
        if not pos:
            continue
        for r in pos[-(2 if len(pos) == 3 else 1):]:
            sign = -c[r-1]
            assert abs(sign)==1
            remainder = [3]+[0]*(r-1)
            for j in pos:
                for i in [j,-j]:
                    q,t = divmod(i,r)
                    remainder[t] += c[j-1] * (sign if q%2 else 1)
            assert remainder == [1]+[0]*(r-1), (c,r,remainder)
            count += 1
    print('signed top and second fold tests, span <=',n,'checks',count)


def cosine(n):
    scale = 64**n
    tests = list(grid(n))
    allowed = {tuple(a*h for a in A) for A in ((1,2,3,4),(1,2,4,5,6),(1,2,4,6,7,8))
               for h in range(1,1+n//max(A))}
    def ruled_out(A):
        for t in tests:
            one_minus_P = -2*(scale + sum(t[a-1] for a in A))
            if one_minus_P > 0 and one_minus_P**2 >= 2*scale**2:
                return True
        return False
    cases = [A for j in range(4,n+1) for A in combinations(range(1,n+1),j)]
    survivors = {A for A in cases if not ruled_out(A)}
    print('cosine max <=',n,'tested',len(cases),'survivors',sorted(survivors))
    assert survivors == allowed


def cancellation(d):
    count = 0
    for v in product(range(d),repeat=3):
        for F in ([1,1,1],[1,-1,1],[1,0,-1,0,1],[-1,0,1,0,-1]):
            u = [0]*(len(v)+len(F)-1)
            for i,x in enumerate(v):
                for j,y in enumerate(F):
                    u[i+j] += x*y
            assert any(v) == any(x%d for x in u)
            count += 1
    print('modulus',d,'least-term cancellation checks',count)


signed(5)
folds(24)
cosine(12)
cancellation(9)
