"""Check the median constant and the distance identities on actual Latin squares."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from random import Random

from bounds import parameters, require


def read_square(P):
    N = len(P)
    ranks = list(range(N))
    L = [[None]*N for _ in P]
    for i, row in enumerate(P):
        require(sorted(row) == ranks)
        for s, v in enumerate(row):
            L[i][v] = s
    require(all(sorted(col) == ranks for col in zip(*L)))
    recovered = [[line.index(x) for x in ranks] for line in L]
    require(recovered == P)
    return [[sum(abs(a-b) for a, b in zip(i, j)) for j in P] for i in P]


def sharp():
    # Trlstanc's order-seven permutation, in the convention of the present paper.
    p = [3, 1, 0, 5, 2, 4, 6]
    P = [p[i:]+p[:i] for i in range(7)]
    D = read_square(P)
    require(Counter(D[i][j] for i in range(7) for j in range(i)) == {18: 14, 20: 7})
    rows = [0, 3, 4, 6]
    M = [[sum(abs(a-b) for a, b in zip(P[i][1:], P[j][1:])) for j in rows]
         for i in rows]
    require(M == [[0,16,17,15], [16,0,15,17], [17,15,0,16], [15,17,16,0]])
    for k in range(4):
        require(all(M[i^k][j^k] == M[i][j] for i in range(4) for j in range(4)))
    for r in (5, 6, 7):
        for U in permutations(range(7), r):
            if list(U) != sorted(U):
                continue
            # A transitive distance matrix has equal sorted rows.
            profiles = {tuple(sorted(D[i][j]-abs(P[i][0]-P[j][0]) for j in U)) for i in U}
            require(len(profiles) > 1)
    print("Order 7, quartet distances", M[0])


def median(m=512):
    # Midpoint values of kappa, dropping the common constant -1/3,
    # scaled by 4m^2. The second half of the rows repeats the first.
    require(m % 2 == 0)
    rows = [sorted((2*min(i,j)+1)**2 + (2*m-2*max(i,j)-1)**2 for j in range(m))
            for i in range(m//2)]
    cost = 0
    for col in zip(*rows):
        center = sorted(col)[len(col)//2]
        cost += sum(abs(v-center) for v in col)
    g = F(cost, 4*m**4)
    require(g-F(1, 2*m) > F(1,32))
    print("Median", m, "half sum", cost, "gamma", g, "after correction", g-F(1,2*m))


def group(n):
    if n == 21:
        # C7 semidirect C3 with the order-three action by doubling.
        return [[(i+pow(2, i//7, 7)*j)%7+7*((i//7+j//7)%3) for j in range(n)]
                for i in range(n)]
    if n == 9:
        return [[(i+j)%3+3*((i//3+j//3)%3) for j in range(n)] for i in range(n)]
    return [[(i+j)%n for j in range(n)] for i in range(n)]


def example(g, n, b, rng):
    N,a,S,R = parameters(n,b)
    G = range(n)
    old = [v for v in range(N) if v != b]
    f = old.copy()
    rng.shuffle(f)
    # The chosen transversal need not be diagonal in the tests.
    c = rng.randrange(n)
    s = [g[i][c] for i in G]
    x = [f[g[i][s[i]]] for i in G]
    require(sorted(s) == list(G) and sorted(x) == old)
    P = [[f[g[i][j]] for j in G] for i in G]
    Q = [row + [x[i]] for i, row in enumerate(P)] + [[None]*n+[b]]
    for i in G:
        Q[i][s[i]], Q[n][s[i]] = b, x[i]
    D = read_square(Q)
    z = [[(d-a)//2 for d in row] for row in D]
    require(sum(abs(3*D[i][j]-N*(N+1)) for i in range(N) for j in range(i))*3 ==
            4*N*(N-1) + 12*sum(2*max(0,-z[i][j])+max(0,z[i][j]-1)
                                for i in range(N) for j in range(i)))
    def clip(y, v):
        return (abs(y-b)+abs(v-b)-abs(y-v))//2

    def shift(p, h):
        return sum(abs(p[i]-p[g[h][i]]) for i in G)

    for h in range(1,n):
        cost = shift(f, h)
        d = shift(x, h)
        require((n+1)//2 <= d//2 <= R)
        require(cost%2 == 0 and d%2 == 0)
        lag = (a-cost)//2
        total = 0
        for i in G:
            j = g[h][i]
            total += z[i][j]
            v = P[j][s[i]]
            require(v == f[g[h][g[i][s[i]]]])
            correction = clip(x[i],v)+clip(x[j],P[i][s[j]])-clip(x[i],x[j])
            require(D[i][j] == cost+2*correction and z[i][j] == correction-lag)
        require((n-2)*lag == S-a+d//2-total)
    return n*(n-1)


if __name__ == "__main__":
    sharp()
    median()
    rng = Random(313017)
    total = count = 0
    for n in (3, 9, 15, 21, 87):
        g = group(n)
        for b in (range(n//2+1) if n < 30 else (0, 4, 16, 17, 18, 19, 35, 42, 43)):
            total += example(g, n, b, rng)
            count += 1
    print("Extension tests", count, "ordered pairs of old rows", total)
