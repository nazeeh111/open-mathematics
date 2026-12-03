"""Exhaust all labelled pivot cuts through five core vertices."""
from itertools import combinations
from math import comb
from triangle_drift import cycle_counts


def check(r):
    pairs = list(combinations(range(r), 2))
    maxima = [0]*(r+1)
    for orientation in range(1 << len(pairs)):
        base = [0]*r
        for edge, (u, v) in enumerate(pairs):
            if orientation >> edge & 1:
                u, v = v, u
            base[u] |= 1 << v
        count = []
        for s in range(1 << r):
            rows = [row | ((1-(s >> i & 1)) << r) for i,row in enumerate(base)]
            count.append(sum(cycle_counts(rows+[s])))
        desc = [sum(count[s ^ (1 << i)] < value for i in range(r))
                for s,value in enumerate(count)]
        for k in range(1,r):
            level = [s for s in range(1 << r) if s.bit_count() == k]
            stable = [s for s in level if desc[s] == 0]
            maxima[k] = max(maxima[k],len(stable))
            assert len(stable)*(1+max(k,r-k)) <= comb(r,k)
            for s in stable:
                for a in range(r):
                    for b in range(r):
                        if s >> a & 1 and not (s >> b & 1):
                            t = s ^ (1 << a) ^ (1 << b)
                            assert max(count[t ^ (1 << a)],count[t ^ (1 << b)]) < count[t]
            for t in range(k):
                few = sum(desc[s] <= t for s in level)
                assert few*(k-t)*(r-k+1) <= len(level)*k*(t+1)
    print('order',r,'labelled cores',1 << len(pairs),'max stable counts by interior level',maxima[1:r])


if __name__ == '__main__':
    for n in range(2,6):
        check(n)
