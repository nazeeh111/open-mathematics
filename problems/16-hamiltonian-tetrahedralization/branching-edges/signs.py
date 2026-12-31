"""Check all local sign conditions in the hierarchy lambda >> delta >> eta
>> xi >> zeta, uniformly for every tetrahedron and every host interior point.

The glyph > here orders successive choices, not numerical magnitudes alone.
Each variable after lambda is taken sufficiently small after its predecessors.
All determinants are affine in the barycentric coordinates of the interior
reference point o, so it suffices to compute their four evaluations at a,b,c,d.
Their coefficient at the earliest exponent in reverse lexicographic order
determines the sign. We use only o_b,o_d>0 and the affine sum 1.
"""
from itertools import combinations
from functools import lru_cache
from collections import Counter

# A sparse integer polynomial. All monomials here have at most degree eight
# in lambda and at most four in each other variable, and are encoded as a
# base-16 exponent. Exact divisions use powers of two cleared separately.
def plus(*vs):
    out = {}
    for v in vs:
        for e, x in v.items():
            out[e] = out.get(e, 0) + x
    return {e:x for e,x in out.items() if x}


def scale(k, p):
    return {e:k*x for e,x in p.items()}


def minus(p,q):
    return plus(p,scale(-1,q))


def mul(p,q):
    out = {}
    for e,x in p.items():
        for f,y in q.items():
            out[e+f] = out.get(e+f,0) + x*y
    return {e:x for e,x in out.items() if x}


one = {0:1}
half = (one,2)
lam,delta,eta,xi,zeta = ({16**i:1} for i in range(5))
wedge = tuple(combinations(range(4),2))
unit = lambda x: (tuple(one if i==x else {} for i in range(4)),1)


def along(A,B,num=one,den=2):
    X, a = A
    Y, b = B
    back = minus(scale(den,one),num)
    return tuple(plus(scale(b, mul(x,back)),scale(a,mul(y,num)))
                 for x,y in zip(X,Y)),a*b*den


def points(k):
    P = {s:unit(i) for i,s in enumerate("abcd")}
    o = unit(k)
    def push(A,t):
        return along(A,o,scale(-1,t),1)
    P['p'] = push(along(P['a'],P['c']),delta)
    q = push(P['p'],eta)
    for s in 'ac':
        P[s.upper()] = along(q,P[s])
    for s in 'bd':
        P[s.upper()] = along(q,P[s],mul(lam,lam),1)
    for e,f,r in [('a','b','i'),('c','b','j'),('c','d','k'),('a','d','l')]:
        E,F = P[e.upper()],P[f.upper()]
        P[r] = push(along(E,along(P[e],P[f],lam,1)),xi)
        P[r.upper()] = push(along(E,F),zeta)
    for X,n in P.values():
        assert plus(*X) == {0:n}
        for x in X:
            for exp in x:
                assert exp%16<=2 and all((exp>>shift)%16<=1 for shift in (4,8,12,16))
                assert exp<16**5
    return {v:X for v,(X,n) in P.items()}


basis = tuple(points(k) for k in range(4))


@lru_cache(None)
def pair(k,a,b):
    x,y = basis[k][a],basis[k][b]
    return tuple(minus(mul(x[i],y[j]),mul(x[j],y[i])) for i,j in wedge)


@lru_cache(None)
def oriented(a,b,c,d):
    evaluations = []
    for k in range(4):
        top = pair(k,a,b)
        bot = pair(k,c,d)
        evaluations.append(plus(*(scale(s,mul(x,y)) for x,y,s in
                                 zip(top,bot[::-1],[1,-1,1,1,-1,1]))))
    ex = set().union(*evaluations)
    if not ex:
        return (0,0,0,0)
    return tuple(f.get(min(ex),0) for f in evaluations)


signs = Counter()


def sign(t):
    ordered=sorted(t)
    assert len(set(ordered)) == 4
    inv=sum(a>b for a,b in combinations(t,2))
    u,v,w,z = oriented(*ordered)
    assert u == w,(t,u,v,w,z)
    terms=(u,v-u,z-u)
    s=1 if sum(terms)>0 else -1
    assert all(s*x>=0 for x in terms) and any(terms),(t,terms)
    signs[tuple(bool(x) for x in terms)] += 1
    return s * (-1)**inv


def check():
    seq='pijAlBCkDIJKL'
    visible=('abc acd','abp','bcp','adp aip bip','adA','bAp biA bjp cjp',
             'cBp cjB cdp','cdC','dAp dlA dCp dkC',
             'ABp ABi','BCp BCj','CDp CDk','ADp ADl')
    facet=lambda s: ''.join(sorted(s))
    hull={facet(f) for f in visible[0].split()}
    old='abcd'
    count=0
    for v,raw in zip(seq,visible):
        remove={facet(f) for f in raw.split()}
        assert remove<=hull
        edges=Counter(''.join(e) for f in remove for e in combinations(f,2))
        for f in hull:
            inside={sign(f+p) for p in old if p not in f}
            count+=len(old)-2
            assert len(inside)==1 and ((sign(f+v) not in inside)==(f in remove)),(f,v)
        hull-=remove
        hull.update(facet(e+v) for e,n in edges.items() if n==1)
        old+=v
    for f in hull:
        inside={sign(f+p) for p in old if p not in f}
        count+=len(old)-3
        assert len(inside)==1,(f,inside)
    assert len(hull)==28
    print('Temporary and final facet signs',count)
    for a,g in [('a','Ali'),('b','Bij'),('c','Cjk'),('d','Dkl')]:
        assert all(sign(g+v) == -sign(g+a) for v in old if v not in g+a)
    for f,opposing,targets in [('abc','d','pABiI'),('abc','d','pBCjJ'),
                                 ('acd','b','pCDkK'),('acd','b','pDA lL'.replace(' ',''))]:
        assert all(sign(f+v)==-sign(f+opposing) for v in targets)
    print('Four guard separations and four five-vertex sector tests passed.')
    print('Distinct four-site tests',oriented.cache_info().currsize,'coefficient supports',signs)


if __name__ == '__main__':
    check()
