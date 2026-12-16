"""Check the two-symbol bounds and their constants using integer arithmetic.

Permutation-pair checks below do not assume the two columns extend to a
Latin square. The checks on full tables include noncyclic Latin squares.
"""
from fractions import Fraction as Q
from itertools import permutations, combinations
from attainment import lean_inputs, table


def profile(n):
    m = n//2
    return [m*(n-m)-i*(i+1) for i in range(m)]


def sign(n):
    return [1]*(n//2) + [0]*(n % 2) + [-1]*(n//2)


def raw_action(rank, v):
    return [-sum(abs(i-j)*a for j, a in zip(rank, v)) for i in rank]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def response(column, direction):
    n = len(column)
    x = [direction*y for y in sign(n)]
    v = [x[i] for i in column]
    w = raw_action(column, v)
    h = profile(n)
    scores = h + [0]*(n % 2) + [-a for a in h[::-1]]
    assert w == [direction*scores[i] for i in column]
    assert sum(v) == sum(w) == 0
    assert dot(v, w) == 2*sum(h)
    return v, w


def lower(n, q):
    h = profile(n)
    return 2*sum((x+y)**2 for x,y in zip(h[q:], h[q:][::-1]))


def pair(n, a, b):
    x, w = a
    y, v = b
    m = n//2
    q = m-min(sum(i == j == k for i,j in zip(x,y)) for k in (-1,1))
    sq = sum((i+j)**2 for i,j in zip(w,v))
    assert sq >= lower(n, q)
    return q, sq


def every_permutation(n):
    base = list(range(n))
    a = response(base, 1)
    for p in permutations(base):
        d = sum(abs(i-j) for i,j in enumerate(p))
        for eps in (1, -1):
            q, _ = pair(n, a, response(p, eps))
            if eps == 1:
                assert d >= 2*q*q
            else:
                assert n*n//2-d >= max(0,q-1)**2


def check_latin(P):
    n = len(P)
    s = set(range(n))
    columns = list(zip(*P))
    assert all(set(r) == s for r in P + columns)
    mu = Q(n*(n+1), 3)
    D = [[sum(abs(i-j) for i,j in zip(u,v)) for v in P] for u in P]
    I = sum(abs(D[i][j]-mu) for i,j in combinations(range(n),2))
    a = (n*(n+1)-2)//3
    eq = n % 3 == 1 and I == Q(4*n*(n-1), 9)
    T = 4*sum(profile(n))
    U = a + 2*((n-1)//3)
    tests = [{eps: response(c, eps) for eps in (1,-1)} for c in columns]
    complementary = 0
    for s,t in combinations(range(n), 2):
        for eps in (1,-1):
            x, y = tests[s][1], tests[t][eps]
            q, sq = pair(n, x, y)
            max_val = max(abs(i+j) for i,j in zip(x[1],y[1]))
            assert mu*sq <= mu**2*T + 2*I*max_val**2
            if not eq:
                continue
            assert 2*sq <= (2*U-n+2)*T
            if n % 2 == 0 and q == 0:
                assert eps == -1
                complementary += 1
                signs = x[0]
                for i,j in combinations(range(n),2):
                    if D[i][j] == a+2:
                        assert signs[i]*signs[j] == -1
                for u,c in enumerate(columns):
                    if u != s and u != t:
                        assert all(signs[c.index(i)]+signs[c.index(i+1)] == 0
                                   for i in range(0,n,2))
    if eq and n % 2 == 0 and n > 4:
        assert complementary <= 1
    return complementary


def constants():
    z = Q(1,200)
    c, d = 2-(1+z)**2/2, 1-z
    assert d*c*c-c*d**3/3+d**5/20 > Q(16,9)
    for m in range(1, 501):
        n = 2*m
        u = [m*m+2*i*(m-1-i) for i in range(m)]
        # Direct formula in the interpolation range and the recurrence after.
        g = [sum((n-1-2*j)*x for j,x in enumerate(u))]
        prefix = 0
        for x in u[:-1]:
            prefix += x
            g.append(g[-1]-2*prefix)
        if m <= 60:
            assert g == [sum((n-1-2*max(i,j))*x for j,x in enumerate(u)) for i in range(m)]
        w = 2*sum((x+y)**2 for x,y in zip(g,g[::-1]))
        t = 4*dot(u,g)
        f = ((122*m-6952)*m**6 + (9755*m-12799)*m**4
             + (9230*m-7276)*m**2 + 3312*m-1584)
        assert 945*(3*w-(4*m*m+3*m-1)*t) == 2*m*(m-1)*f
        if m >= 56:
            assert 3*w > (4*m*m+3*m-1)*t


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so that checks are active.")
    constants()
    for n in range(2, 8):
        every_permutation(n)
    print("Checked both signs for every relative permutation of orders 2 through 7.")
    # The order-4 exception is genuine, with two complementary pairs.
    assert check_latin(table([0, 1, 3, 2])) == 2
    seqs = lean_inputs()
    for n in (1,4,7,10,13,16,22,25,82,85):
        check_latin(table(seqs[n]))
    for n in (2,4,8,16,32):
        check_latin([[i ^ j for j in range(n)] for i in range(n)])
    for m in (3,5,11):
        # Product of two elements of the dihedral group of order 2m.
        check_latin([[(i + (-1)**a*j) % m + m*((a+b) % 2)
                      for b in (0,1) for j in range(m)]
                     for a in (0,1) for i in range(m)])
    print("Cyclic, binary-vector and dihedral tables passed. Checked constants through 1000.")
