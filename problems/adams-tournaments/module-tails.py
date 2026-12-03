"""Check the length and tail ratios directly on all exterior orientations through order four."""
from itertools import combinations
from math import comb, isqrt
from runpy import run_path
from pathlib import Path
from triangle_drift import cycle_counts


def extend(m, a, b, mask):
    n = m+a+b
    rows = [0]*n
    # Use a transitive module, with a closing triangle when its order permits.
    for i,j in combinations(range(m),2):
        u,v = (j,i) if i == 0 and j == 2 else (i,j)
        rows[u] |= 1 << v
    for i in range(m):
        for j in range(m,m+a):
            rows[j] |= 1 << i
        for j in range(m+a,n):
            rows[i] |= 1 << j
    arcs = []
    for bit,(i,j) in enumerate(combinations(range(m,n),2)):
        u,v = (j,i) if mask >> bit & 1 else (i,j)
        rows[u] |= 1 << v
        if u >= m+a and v < m+a:
            arcs.append((u,v))
    return rows,arcs


def run():
    checked = 0
    for m in range(1,5):
        for a,b in [(1,1),(1,2),(2,1),(2,2)]:
            for mask in range(1 << ((a+b)*(a+b-1)//2)):
                rows,arcs = extend(m,a,b,mask)
                n = len(rows)
                base = cycle_counts(rows)
                if not base[n]:
                    continue
                t = 2 if any(u != y and v != z for u,v in arcs for y,z in arcs) else 1
                gain,loss = [0]*(n+1),[0]*(n+1)
                for u,v in arcs:
                    g = rows.copy()
                    g[u] ^= 1 << v
                    shared = cycle_counts(g)
                    g[v] |= 1 << u
                    after = cycle_counts(g)
                    for l in range(3,n+1):
                        gain[l] += after[l]-shared[l]
                        loss[l] += base[l]-shared[l]
                for l in range(3,n+1):
                    s = m-(n-l)
                    if s > 2*(t-1):
                        assert loss[l] and (s-t+1)*gain[l] <= (t-1)*loss[l]
                    # m >= (sqrt(8)-1)*t iff (m+t)^2 >= 8*t^2.
                    if s >= 0 and (s+t)**2 >= 8*t*t:
                        assert gain[l] < loss[l]
                    if (m+t)**2 >= 8*t*t:
                        assert sum(gain[l:]) < sum(loss[l:])
                    if m >= 2*t:
                        assert sum(loss[l:]) and (m-t+1)*sum(gain[l:]) <= t*sum(loss[l:])
                checked += 1
    print('strong fixtures checked',checked)


def threshold_tests():
    helpers = run_path(str(Path(__file__).with_name('module-short-paths.py')))
    boxes = helpers['mandatory_boxes']
    for k in (6,18,24,48):
        m = isqrt(8*k*k)+1-k
        for flipped in (False,True):
            counts = []
            for j in (k-1,k):
                profile = []
                for s in range(m+1):
                    value = comb(m,s)*boxes(s,j,0)
                    if flipped and s >= 2:
                        value += comb(m-2,s-2)*j*(boxes(s-2,j-1,2)-boxes(s-2,j-1,0))
                    profile.append(value)
                assert sum(profile) == helpers['tuples'](m,j,flipped)
                counts.append(profile)
            assert all(sum(counts[1][h:]) > sum(counts[0][h:]) for h in range(m+1))
            assert counts[1][-1] > counts[0][-1]
        print('exact occupancy and all tails checked for both chain examples',m,k)


if __name__ == '__main__':
    run()
    threshold_tests()
