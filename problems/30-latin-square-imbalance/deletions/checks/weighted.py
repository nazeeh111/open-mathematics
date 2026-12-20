"""Check the weighted correction at ties, and the arithmetic of the sharp bound."""
from fractions import Fraction as F
from itertools import combinations, product
from repair import perfect, folded


def ceil_half(a):
    return -((F(1, 2)-a)//1)


def weight(v):
    return 6*v*(1-v)


def tests():
    count = 0
    grid = [F(x, 9) for x in range(10)]
    # Pairwise independence gives largest-coordinate probabilities at least
    # one quarter. Test every vertex and a rational grid inside that triangle.
    for i, j in product(range(6, 13), repeat=2):
        k = 24-i-j
        if k < 6:
            continue
        u, v = F(2, 3)-F(i, 12), F(2, 3)-F(j, 12)
        assert u+v+F(2, 3)-F(k, 12) == 0
        for A, B in product(grid, repeat=2):
            M = abs(A-B)+A*(1-A)+B*(1-B)
            for s, t in product([0, 1], repeat=2):
                term = F(2, 3)-M+s*weight(A)*u+t*weight(B)*v
                assert abs(term) <= F(2, 3)
                count += 1
    return count


def offsets(p):
    q = perfect(p)
    N = len(q)
    R = [(F(2*t+1, 2*N)) for t in range(N)]
    ties = steps = 0
    for r in range(1, N):
        n = N-r
        C = [(j*2+1) % N for j in range(r)]
        if len(set(C)) != r:
            C = list(range(r))
        for t in R:
            floor = (n*t)//1
            ties += floor == n*t
            assert floor+F(1, 2)-n*t == r*t-ceil_half(r*t)
        for i, row in enumerate(q):
            data = [R[v] for v in row]
            removed = [data[y] for y in C]
            keep = [t for t in data if t not in removed]
            for k in range(n+1):
                t = F(k, n)
                b = sum(x < t for x in keep)-k
                assert b == ceil_half(r*t)-sum(x < t for x in removed)
                steps += 1
    return steps, ties


def connected(p, r, k, w):
    # Exact weighted fractional correction by solving the graph Laplacian.
    Q = perfect(p)
    N, n = len(Q), len(Q)-r
    R = list(range(r))
    C = [(3*j+1) % N for j in range(r)]
    assert len(set(C)) == r
    rows = list(range(r, N))
    cols = [x for x in range(N) if x not in C]
    q = [[F(2*v+1, 2*N) for v in row] for row in Q]
    t = F(k, n)
    d = [sum(q[i][x]<t for x in cols)-k for i in rows]
    d.extend(k-sum(q[i][x]<t for i in rows) for x in cols)
    assert sum(d) == 0
    arcs = []
    for I, i in enumerate(rows):
        for J, x in enumerate(cols):
            if not k-w <= n*q[i][x] < k+w:
                continue
            sign = 1 if q[i][x] < t else -1
            v = d[I]
            for y, h in zip(C, R):
                # Stress the identity with both used and suppressed terms.
                keep = folded(p, (h+1)*pow(i+1, -1, p)) > 2
                v += keep*weight(q[i][y])*(t-int(q[h][x]<t))
            arcs.append((I, n+J, sign, (5*r+sign*v*F(1, 2))/w))
    m = 2*n
    a = [[F(0) for _ in range(m)]+[F(y)] for y in d]
    for i, j, s, f in arcs:
        for v, u, z in ((i, j, s), (j, i, -s)):
            a[v][v] += 1
            a[v][u] -= 1
            a[v][-1] -= z*f
    # Fix the additive constant by setting the last potential to zero.
    for i in range(m-1):
        u = a[i][i]
        assert u
        a[i] = [v/u for v in a[i]]
        for j in range(m-1):
            if i == j or not a[j][i]:
                continue
            h = a[j][i]
            a[j] = [x-h*y for x, y in zip(a[j], a[i])]
    potentials = [t[-1] for t in a[:-1]] + [0]
    net = [F(0)]*m
    for i, j, s, f in arcs:
        y = f+s*(potentials[i]-potentials[j])
        assert 0 <= y <= 1
        net[i] += s*y
        net[j] -= s*y
    assert net == d
    return len(arcs)


def transfers():
    return [connected(*case) for case in [(41, 1, 9, 8), (59, 1, 14, 9), (83, 2, 18, 16)]]


def comparison():
    # Use all sign-compatible triples for one deletion, with h scaled to 1.
    # These are the first-order terms of the proof, not distances of a repair.
    # Use integers scaled by 3*(2N)^4 to compare the extremes.
    p = 89
    Q = perfect(p)
    N = len(Q)
    n = 2*N
    orig = bounded = 0
    for j, i in combinations(range(1, N), 2):
        X, Y = Q[i], Q[j]
        gi = gj = 0
        U, V = [0]*(N+1), [0]*(N+1)
        for x, (a, b) in enumerate(zip(X, Y)):
            s = 1 if a > b else -1
            gi += s*(2*a+1-n*int(x<a))
            gj -= s*(2*b+1-n*int(x<b))
            U[a], V[b] = s, -s
        def suffix(arr):
            return [sum(arr[k+1:]) for k in range(N)]
        U, V = suffix(U), suffix(V)
        def good(x):
            return not any(folded(p, (x+1)*y) <= 3 for y in range(1, 4))
        gi0, gj0 = gi*good(i), gj*good(j)
        for a, b in zip(X, Y):
            A, B = 2*a+1, 2*b+1
            base = 2*n**4-6*n**3*(abs(a-b)+U[a]+V[b])
            orig = max(orig, abs(base+6*n*n*(gi+gj)))
            bounded = max(bounded, abs(base+36*(A*(n-A)*gi0+B*(n-B)*gj0)))
    assert bounded < 2*n**4 < orig
    return F(orig, 3*n**4), F(bounded, 3*n**4)


if __name__ == "__main__":
    print("integer comparison terms", comparison(), flush=True)
    print("corrected arcs", transfers(), flush=True)
    print("cut counts and ties", [offsets(p) for p in [5, 7, 11, 17, 23, 31]], flush=True)
    print("weighted comparisons", tests())
