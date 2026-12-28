"""Reconstruct the domains of the word tests without using the C++ bases.

Rows are made from differences of the minority positions, with one
coefficient per physical site. The count for each interval is compared
with the recorded rank histogram before any sign tests are used.
"""
from collections import Counter

from phase import check_input
from runtime import run
from correlations import read_summary


def kernel(matrix):
    """Index the kernel by free coordinates in increasing column order."""
    a = [[x % 3 for x in row] for row in matrix]
    pivots, free = [], []
    width = len(a[0])
    for j in range(width):
        k = len(pivots)
        h = next((i for i in range(k, len(a)) if a[i][j]), None)
        if h is None:
            free.append(j)
            continue
        a[h], a[k] = a[k], a[h]
        a[k] = [a[k][j]*x % 3 for x in a[k]]
        for i in range(len(a)):
            if i != k and a[i][j]:
                a[i] = [(x - a[i][j]*y) % 3 for x,y in zip(a[i], a[k])]
        pivots.append(j)
    directions = []
    for j in free:
        z = [0]*width
        z[j] = 1
        for i,col in enumerate(pivots):
            z[col] = -a[i][j] % 3
        assert all(sum(x*y for x,y in zip(z,row)) % 3 == 0 for row in matrix)
        directions.append(z)
    return free, directions


def matrices(w):
    # The two coordinates are t mod 3 and j mod 37.
    site, depth, R = {}, {}, {}
    n = 0
    for t in range(3):
        R[t,0] = w[7*t+6]
        for i in range(6):
            x = w[7*t+i]
            for s in (1,-1):
                for k in range(3):
                    c = t, s*2**i*10**k % 37
                    assert c not in R
                    R[c] = x
                    if abs(x) == 1:
                        site[c] = n
                        depth[c] = k
                n += abs(x) == 1
    assert len(R) == 111 and len(site) == 3*n
    M,T = [],[]
    for h in (0,1):
        for i in range(6 if h == 0 else 12):
            # 2^6 and -1 need not coincide, use the negative representative.
            d = 2**(i%6)*(1 if i < 6 else -1)
            a,b = [0]*n,[0]*n
            for p in R:
                v = ((p[0]+h)%3, (p[1]+d)%37)
                for u,sgn in ((p,-1),(v,1)):
                    if u in site:
                        l = site[u]
                        a[l] += sgn*R[p]*R[v]
                        b[l] += 2*depth[u]*sgn*R[p]*R[v]
            M.append(a)
            T.append(b)
    return M,T


def counts_by_interval(M,T,ranges):
    n = len(M[0])
    free, dirs = kernel(M)
    k = len(free)
    combined = [a+b for a,b in zip(M,T)] + [[0]*n+a for a in M]
    assert kernel(combined)[0] == free + [j+n for j in free]
    fixed = [[row[i]+row[i+1] for i in range(0,n,2)] for row in M]
    f = len(kernel(fixed)[0])
    # Each column is the mirror of one kernel direction, in free coordinates.
    reflect = []
    for col in dirs:
        p = [col[i^1] for i in range(n)]
        assert all(sum(x*y for x,y in zip(p,row)) % 3 == 0 for row in M)
        reflect.append([p[j] for j in free])
    def image(code):
        v = [0]*k
        for col in reflect:
            code, c = divmod(code,3)
            if c:
                v = [(x+c*y)%3 for x,y in zip(v,col)]
        assert code == 0
        out = 0
        for x in reversed(v):
            out = 3*out+x
        return out

    left = fixed_count = reps = 0
    for row in ranges:
        _, lo, hi = row[:3]
        assert left == lo and row[3] == n and row[5] == k
        left = hi
        keep = 0
        for code in range(lo, hi):
            other = image(code)
            keep += (code <= other)
            fixed_count += (code == other)
        assert keep == sum(row[14:33])
        reps += keep
    assert left == 3**k and fixed_count == 3**f and 2*reps == 3**k + fixed_count
    total = reps*3**(k-1) + 2*3**(k-1)-1
    assert total == sum(row[6] for row in ranges)
    return n,k,f,reps,total


def main():
    src = run('classify')
    templates = check_input(src)
    data = read_summary(src)
    totals = Counter()
    for t in range(18):
        j = 21*(t%2)
        M,T = matrices(templates[t//2][j:j+21])
        ranges = [v for key,v in data.items() if key[0] == t]
        tested = counts_by_interval(M,T,ranges)
        print('Word', t, 'sites, dimension, fixed dimension, representatives, choices', tested)
        totals[tested] += 1
    assert sum(key[-1]*count for key,count in totals.items()) == 54190170513
    print('All 842 domains checked.')


if __name__ == '__main__':
    main()
