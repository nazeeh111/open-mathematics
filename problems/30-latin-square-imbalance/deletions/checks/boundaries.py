"""Cyclic averages checking the two weights in the boundary calculation."""
from fractions import Fraction as F
from itertools import combinations
from random import Random
from repair import perfect


def jump_check(n, cuts, w):
    cuts = sorted(cuts)
    gaps = [(b-a) % n for a, b in zip(cuts, cuts[1:]+cuts[:1])]
    assert min(gaps) >= 4*w and sum(gaps) == n
    midpoint = [0]*n
    left, right = [0]*n, [0]*n
    for a, r, g in zip(cuts, gaps, gaps[-1:]+gaps[:-1]):
        for k in range(r):
            midpoint[(a+k) % n] = r-1-2*k
        for k in range(w):
            left[(a-1-k) % n] = r+g
            right[(a+k) % n] = r+g
    # A uniform cyclic translation at any rank averages each of these lists.
    assert sum(midpoint) == 0
    assert sum(left) == sum(right) == 2*n*w
    return 1


def flux_check(Q, R, C, k, w):
    N = len(Q)
    n = N-len(C)
    r = N-n
    rows = [i for i in range(N) if i not in R]
    cols = [i for i in range(N) if i not in C]
    T = [[((2*Q[i][x]+1)*n)//(2*N) for x in cols] for i in rows]
    a = [sum(t < k for t in row)-k for row in T]
    b = [sum(t < k for t in col)-k for col in zip(*T)]
    assert sum(a) == sum(b)
    assert max(map(abs, a+b)) <= r+1
    outgoing = [0]*n
    incoming = [0]*n
    extra = [0]*n
    degree = [0]*n
    signed = [0]*n
    for i in range(n):
        for j in range(n):
            if not k-w <= T[i][j] < k+w:
                continue
            s = 1 if T[i][j] < k else -1
            f = F(4*r+s*(a[i]+b[j]), 2*w)
            assert 0 <= f <= F(3*r+1, w)
            outgoing[i] += s*f
            incoming[j] += s*f
            degree[i] += 1
            signed[i] += s
            extra[i] += b[j]
    assert sum(outgoing)-sum(a) == sum(incoming)-sum(b)
    for i in range(n):
        assert 2*w*(outgoing[i]-a[i]) == 4*r*signed[i]+(degree[i]-2*w)*a[i]+extra[i]
    # Algebraic formula for the signed comparison after dropping columns.
    for i, j in combinations(range(n), 2):
        sign = [1 if x > y else -1 for x, y in zip(Q[rows[i]], Q[rows[j]])]
        total = 0
        for x in range(N):
            def row_move(h):
                t = Q[rows[h]][x]
                return r*F(2*t+1, 2*N) - sum(Q[rows[h]][z] < t for z in C)
            total += sign[x]*(row_move(i)-row_move(j))
        main = 0
        for z in C:
            for x in range(N):
                main += sign[x]*(int(Q[rows[i]][x] > Q[rows[i]][z]) -
                                 int(Q[rows[j]][x] > Q[rows[j]][z]))
        assert total == F(r*(N+1), 3)-main
    return n


if __name__ == "__main__":
    gen = Random(43951)
    examples = 0
    for w in [1, 2, 3, 6, 20]:
        for _ in range(60):
            gaps = gen.choices(range(4*w, 15*w), k=gen.randrange(2, 20))
            cuts = [sum(gaps[:j]) for j in range(len(gaps))]
            examples += jump_check(sum(gaps), cuts, w)
    lines = 0
    for p in [11, 23, 43, 59]:
        q = perfect(p)
        for r in range(1, min(5, len(q)-1)):
            n = len(q)-r
            R = gen.sample(range(len(q)), r)
            C = gen.sample(range(len(q)), r)
            lines += flux_check(q, R, C, n//2, max(1, n//4))
    print("spacing patterns, line fluxes", examples, lines)
