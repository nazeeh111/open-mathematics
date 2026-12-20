"""Check kernel, spectrum and orientation formulas against ordinary distances."""
from itertools import combinations
from math import cos, pi
from random import Random
from repair import folded, perfect


def H(p, a):
    t = a % p
    return t*(p-t)


def profile(p, C):
    # Scale Y by 3*p^2.
    return [sum(p*p - 6*H(p, x*t) for x in C) for t in range(p)]


def kernel(p, a, b):
    # K(a/p,b/p) times 3*p^2, computed independently of H.
    return 3*p*abs(a-b) - 3*a*(a-p) - 3*b*(b-p) - 2*p*p


def identities(p, C):
    N = (p-1)//2
    val = profile(p, C)
    assert sum(val) == len(C)*p
    for i in range(p):
        for j in range(i+1):
            a = sum(kernel(p, 2*folded(p, x*i), 2*folded(p, x*j)) for x in C)
            assert val[(i+j) % p] + val[(i-j) % p] == -a
    # Finite Fourier transform of 1/3-2H, including the constant term.
    base = profile(p, [1])
    weights = [sum(v*cos(2*pi*i*t/p) for t, v in enumerate(base))/p
               for i in range(p)]
    assert min(weights) > 0 and abs(weights[0]-1) < 1e-7
    B = [2*sum(cos(2*pi*x*t/p) for x in C) for t in range(p)]
    for i, y in enumerate(val):
        assert abs(2*y-sum(w*B[i*t % p] for t, w in enumerate(weights))) < 1e-5
    if p >= 7:
        assert 2*weights[1] > sum(weights)/2
    for c in C:
        z = profile(p, [c])
        assert sum(a*b for a, b in zip(val, z)) >= sum(a*a for a in z)
    assert sum((v+w)**2 for v in val for w in val) == (
        2*p*sum(v*v for v in val) + 2*sum(val)**2)
    return p*(p+1)//2


def orientation(p):
    N = (p-1)//2
    Q = perfect(p)
    worst = 0
    for j in range(1, N):
        d = [1 if x > y else -1 for x, y in zip(Q[0], Q[j])]
        assert d == [
            (1 if ((j+2)*x*pow(2,-1,p)) % p <= N else -1) *
            (1 if (-j*x*pow(2,-1,p)) % p <= N else -1)
            for x in range(1, N+1)]
        bias = sum(d)
        worst = max(worst, abs(bias))
        # Thresholds on both axes, using the empirical CDF instead of midpoints.
        row, col = [0]*(N+1), [0]*(N+1)
        for x, y in zip(Q[0], Q[j]):
            row[x], col[y] = d[x], -d[x]
        for i in reversed(range(N)):
            row[i] += row[i+1]
            col[i] += col[i+1]
        for a, b in combinations(range(N+1), 2):
            assert 0 <= b-a+row[a]+col[b] <= N+bias
            assert 0 <= b-a+row[b]+col[a] <= N-bias
    return N-1, worst


def cross_terms(p):
    rows = perfect(p)
    n = len(rows)
    for j, v in enumerate(rows[1:], 1):
        between = [sum(min(a, b) < c < max(a, b)
                       for a, b, c in zip(rows[0], v, w)) for w in rows]
        assert sum(between) == n*(n+1)//3-n
        for h in range(1, n):
            if h == j:
                continue
            d = sum(abs(a-b)-abs((a-int(a>c))-(b-int(b>c)))
                    for a, b, c in zip(rows[0], v, rows[h]))
            assert d == between[h]
    return (n-1)*(n-2)


if __name__ == "__main__":
    g = Random(3201)
    pairs = lines = triples = 0
    for p in [3, 5, 7, 11, 17, 23, 29, 47, 59, 89, 101, 179]:
        n = (p-1)//2
        for r in sorted({1, min(2, n), n//2+1, n}):
            pairs += identities(p, g.sample(range(1, n+1), r))
        count, _ = orientation(p)
        lines += count
        if p > 3:
            triples += cross_terms(p)
    print("kernel identities, orientations, projected triples", pairs, lines, triples)
