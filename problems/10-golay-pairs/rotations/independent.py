"""Independent checks for the lower bound on nondyadic stages.

Run with python3 independent.py. No imports from the artifact.
Exponent vectors are exact powers of three independent indeterminates.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod
from time import process_time

SIGNS = (-1, 1)
Z, X, Y = (0, 0, 0), (1, 0, 0), (0, 1, 0)


def odd(n):
    while n % 2 == 0:
        n //= 2
    return n


def divisors(n):
    return {x for k in range(1, isqrt(n)+1) if n % k == 0 for x in (k, n//k)}


def numerators(d, p):
    for full in (p, 2*p):
        if full > d*d:
            u = isqrt(full - d*d)
            if u*u + d*d == full and gcd(u, d) == 1 and (u, d) != (1, 1):
                yield u


def arithmetic():
    # Enumerate divisors of the available norm directly. The allowed
    # denominators are checked through all divisors, without factorization.
    def allowed(d):
        return odd(d) > 1 and all(q % 4 != 3 for q in divisors(d))

    single = sorted((u,d) for p in divisors(85) for d in range(2,isqrt(170)+1)
                    if allowed(d) for u in numerators(d,p))
    assert single == [(1,13),(3,5)]
    pairs = set()
    for d in range(3, isqrt(339)+1):
        for e in range(d, 339//d+1):
            if not allowed(d) or not allowed(e):
                continue
            budget = 85*odd(d)*odd(e)
            for p in divisors(budget):
                for u in numerators(d, p):
                    for q in divisors(budget//p):
                        for w in numerators(e, q):
                            pairs.add((u,d,w,e,budget//p//q))
    assert pairs == {(1,5,1,13,5), (1,5,16,13,1), (2,5,3,29,1)}
    dyadic = {p: sorted((u,d) for d in (1,2,4,8,16) for u in numerators(d,p))
              for p in (5,13,29,65)}
    assert dyadic == {5:[(1,2),(2,1),(3,1)],13:[(3,2),(5,1)],
                      29:[(5,2)],65:[(1,8),(7,4),(8,1)]}, dyadic
    for suffix, excess in [([(1,8)],6), ([(3,2),(1,2)],4), ([(5,1),(1,2)],1)]:
        params = [(1,2),(1,5),(1,13)] + suffix
        assert prod(1+Fraction(u,d)**2 for u,d in params)*2**excess == 85
    for b, t in ((8,1),(2,3)):
        for s,p,q,c in product(SIGNS, repeat=4):
            # Opposite residues at 5 and 13, respectively.
            reflected = (13*s + 2*q) % 5 == 0 and (b*p + 5*c*t) % 13 == 0
            assert reflected == (q == s and c == (p if b == 8 else -p))
    print("single", single, "pairs", sorted(pairs), "dyadic", dyadic)


def inc(u, v):
    return tuple(a+b for a,b in zip(u,v))


def sub(u, v):
    return tuple(a-b for a,b in zip(u,v))


def add(P, Q, k=1):
    out = P.copy()
    for u,c in Q.items():
        out[u] = out.get(u,0) + k*c
    return {u:c for u,c in out.items() if c}


def scale(P, k):
    return {u:c*k for u,c in P.items()}


def mul(P, Q):
    out = Counter()
    for u,c in P.items():
        for v,d in Q.items():
            out[inc(u,v)] += c*d
    return {u:c for u,c in out.items() if c}


def mod(M):
    return tuple({u:1 for u,c in P.items() if c%2} for P in M)


def divide(M, k):
    assert all(c%k == 0 for P in M for c in P.values())
    return tuple({u:c//k for u,c in P.items() if c} for P in M)


def norm(M, expected):
    for j in (0,1):
        assert sum(c*c for P in M[j::2] for c in P.values()) == expected


def core(b, s, p, hs):
    # Count complete internal paths by exponent tuple, fixing both endpoints.
    # Each internal edge separately chooses its upper or lower coordinate.
    r = len(hs)
    edges = list(range(r+1))
    edge_vars = edges + edges[::-1] + edges
    factors = [(2,s)] + [(1,h) for h in hs] + [(5,p)]
    factors += [(1,-h) for h in hs[::-1]] + [(13,s)]
    factors += [(1,h) for h in hs] + [(b,p if b==8 else -3*p)]
    result = [Counter() for _ in range(4)]
    for path in product((0,1), repeat=len(edge_vars)):
        powers = [0,0,0]
        for var, bit in zip(edge_vars,path):
            powers[var] += bit
        for i,j in product((0,1), repeat=2):
            vertices = (i,) + path + (j,)
            weight = prod(d if a==c else (a-c)*t
                          for (d,t),a,c in zip(factors,vertices,vertices[1:]))
            result[2*i+j][tuple(powers)] += weight
    U = divide(result,65)
    norm(U, (340 if b == 8 else 68)*8**r)
    return U


def transpose(M):
    return M[0],M[2],M[1],M[3]


def post(M, delay, t, d=1):
    out = []
    for P,Q in (M[:2], M[2:]):
        shifted = {inc(u,delay):c for u,c in Q.items()}
        out.extend((add(scale(P,d), shifted,t), add(scale(shifted,d), P,-t)))
    return tuple(out)


def right(M, delay, h):
    return divide(post(M,delay,h),2)


def left(M, delay, h):
    return transpose(right(transpose(M),delay,-h))


def tables():
    for b, r, expected in (
        (8,2,{1:24,2:24,3:4,4:4,6:4,7:4,8:24,10:4,16:24,20:4,24:4,48:4}),
        (2,1,{2:8,3:8,4:14,6:14,8:8,12:6,16:2})):
        for s,p,*h in product(SIGNS, repeat=r+2):
            U = core(b,s,p,h)
            for j in (0,1):
                weights = [abs(c) for P in U[j::2] for c in P.values()]
                if b == 2:
                    weights += [2*c for c in weights]
                assert Counter(weights) == expected
        print("table", (b,r), "total", sum(expected.values()),
              "absolute sum", sum(x*n for x,n in expected.items()))


def minima(P):
    # Pareto-minimal monomials. A unique minimum survives every positive
    # specialization even when higher monomials collide and cancel.
    return {u for u in P if not any(v!=u and all(a<=b for a,b in zip(v,u)) for v in P)}


def specialized(P, x, y):
    out = Counter()
    for (a,b,c), d in P.items():
        assert c == 0
        out[a*x+b*y] += d
    return {i:d for i,d in out.items() if d}


def bridge():
    cases = defaultdict(set)
    ends = Counter()

    def visit(M,i,j):
        norm(M, 85*2**(5-i-j))
        if i+j == 4:
            assert (i,j)==(1,3)
            assert all(a<=6 and b<=4 and c==0 for P in M for a,b,c in P)
            ends[sum(len(P) for P in M[::2])] += 1
            return
        vals=[]
        for P in mod(M):
            v, = minima(P)
            vals.append(v)
            for x,y in ((1,1),(2,1),(1,2),(10**50+3,10**51+7)):
                assert min(t for t,d in specialized(P,x,y).items() if d%2) == v[0]*x+v[1]*y
        a,b = sub(vals[0],vals[2]), sub(vals[0],vals[1])
        cases[i,j].add((a,b))
        assert a == (X if i==0 else Z)
        assert b in ({Y} if j==0 else ({X,sub(Z,X)} if j<3 else {Z}))
        for h in SIGNS:
            if a == X:
                visit(left(M,a,h),i+1,j)
            if b in (X,Y):
                visit(right(M,b,h),i,j+1)

    for s,p,h in product(SIGNS,repeat=3):
        visit(core(8,s,p,[h]),0,0)
    assert len(cases) == 7 and sum(ends.values()) == 128 and max(ends)<=70
    print("bivariate states", sorted(cases), "terminal support distribution", dict(ends))


def univar(*degrees):
    return {(a,0,0):1 for a in degrees}


def outer(x,y):
    return tuple(mul(u,v) for u in x for v in y)


def permute(M):
    for A in (M, M[2:]+M[:2]):
        yield A
        yield (A[1], A[0], A[3], A[2])


def identify(M):
    return tuple({(a,0,0):d for a,d in specialized(P,1,1).items()} for P in M)


def one_delay():
    f = (univar(1), univar(0))
    g = (univar(0,2,3), univar(0,1,3))
    LR = tuple(univar(*a) for a in [(1,3),(2,3,4),(1,2,3),(2,4)])
    RR = tuple(univar(*a) for a in [(2,4),(2,3,4),(1,2,3),(1,3)])
    # In the two exceptional ties of the least-exponent argument, one
    # contraction becomes exactly (T^3,T^3) mod 2.
    assert mod(tuple(add(LR[i+1],mul(univar(1),LR[i])) for i in (0,2))) == (univar(3),)*2
    assert mod(tuple(add(RR[i],mul(univar(1),RR[i+2])) for i in (0,1))) == (univar(3),)*2
    count = Counter()
    for s,p,h,k in product(SIGNS,repeat=4):
        for b in (2,8):
            U = core(b,s,p,[])
            assert mod(U)==outer((univar(1,2),univar(0,1)),f)
            L,R = left(U,X,h), right(U,X,k)
            assert mod(L) in (outer(g,f),outer(g[::-1],f))
            V = right(L,X,k)
            if b == 8:
                assert mod(R) in [outer((univar(2),univar(1)),a) for a in (f,f[::-1])]
                assert mod(V) in permute(LR)
                norm(V,85)
                count["LR8"] += 1
                W = post(R,X,h)
                if not any(mod(W)):
                    W = divide(W,2)
                    norm(W,85)
                    assert mod(W) in (RR,(RR[1],RR[0],RR[3],RR[2]))
                    count["RR8"] += 1
                continue
            assert mod(R) in (outer(f,g),outer(f,g[::-1]))
            norm(V,17)
            assert all(Z in P for P in mod(V))
            assert max(abs(c) for P in V for c in P.values()) == 2
            count["LR2"] += 1

            for delta in SIGNS:
                # A between U and H. Keep T=X, z^v=Y algebraically independent.
                UA = right(post(U,inc(X,Y),delta,2),Y,k)
                norm(UA,170)
                common = {(i,j,0):1 for i in (1,2) for j in (0,2)}
                row = tuple(add(common,mul({Y:1},a)) for a in g)
                assert mod(UA) in (outer(f,row),outer(f,row[::-1]))
                assert all(minima(P)=={X,Y} for P in mod(UA)[2:])
                VA = left(UA,X,h)
                assert VA == right(post(L,inc(X,Y),delta,2),Y,k)
                norm(VA,85)
                assert all(minima(P)=={X,Y} for P in mod(VA))
                for x,y in ((1,2),(2,1),(7,3),(10**80,10**80+1)):
                    for P in mod(VA):
                        assert min(t for t,d in specialized(P,x,y).items() if d%2) == min(x,y)
                count["A independent"] += 1

                # v=l. Test every possible second right division and the mixed case.
                tied = identify(UA)
                assert mod(tied) in (outer(f,(univar(2),univar(3))),
                                     outer(f,(univar(3),univar(2))))
                W = post(tied,X,h)
                finals = [identify(VA)]
                if not any(mod(W)):
                    finals.append(divide(W,2))
                    count["A RR tied"] += 1
                for N in finals:
                    norm(N,85)
                    assert all(a<=7 and b==c==0 for P in N for a,b,c in P)
    assert count["RR8"] and count["A RR tied"]
    print("one-delay cases", dict(count))


def midpoint():
    # Fold the centered A and check the extra right test after a direct
    # division on the right of U_2. The constant term is nonzero regardless
    # of all positive delays.
    I = (univar(0),{}, {}, univar(0))
    B = tuple(univar(*a) for a in [(0,1,2),(0,2),(0,2),(0,1,2)])
    for delta,h,k in product(SIGNS, repeat=3):
        H = post(I,Z,h)
        folded = right(post(H,X,delta,2),X,k)
        assert mod(folded) in (B,(B[1],B[0],B[3],B[2]))
        assert all(Z in P for P in mod(folded))
        for s,p,t in product(SIGNS,repeat=3):
            R = right(core(2,s,p,[]),X,t)
            assert mod(R)[2].get(Z) == 1
            # Taking constant terms replaces both intervening delays by
            # diag(1,0), so this product is the scalar surviving at z=0.
            assert mod(R)[2][Z] * mod(folded)[0][Z] == 1
    print("64 midpoint checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization")
    start = process_time()
    arithmetic()
    tables()
    bridge()
    one_delay()
    midpoint()
    print("All checks passed. CPU seconds %.3f" % (process_time()-start))
