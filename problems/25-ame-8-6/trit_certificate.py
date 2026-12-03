"""Exact physical flattenings after a Fourier transform on the four column trits."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import numpy as np
from trit_six import CHECKS, GRAPH

HERE = Path(__file__).resolve().parent


def trits(n):
    return np.array(list(product(range(3), repeat=n)), dtype=np.int64)


def blocks(side, coeff):
    other = [i for i in range(8) if i not in side]
    graph, checks = np.array(GRAPH), np.array(CHECKS)
    labels, logical = trits(4), trits(2)
    displacement = logical @ checks[:,other] % 3
    cross = labels @ graph[np.ix_(side,other)] % 3
    phase = labels @ checks[:,side].T @ logical.T % 3
    powers = np.array([27,9,3,1])
    targets = ((cross[:,None,:] + displacement) % 3) @ powers
    bit_order = list(side) + other + [8,9]
    z = coeff.reshape((2,)*8+(9,2)).transpose(bit_order).reshape(16,16,9,2)
    groups = defaultdict(list)
    for r, dest in enumerate(targets):
        groups[tuple(sorted(set(dest)))].append(r)
    columns = [h for dest in groups for h in dest]
    assert sorted(columns) == list(range(81))
    for dest, rows in groups.items():
        assert len(rows) == len(dest)
        size = 16*len(rows)
        a = np.zeros((size,size), dtype=np.int64)
        b = np.zeros_like(a)
        for i,r in enumerate(rows):
            for t,h in enumerate(targets[r]):
                j = dest.index(h)
                x,y = z[:,:,t,0], z[:,:,t,1]
                u,v = ((x,y),(-y,x-y),(y-x,-x))[phase[r,t]]
                sl = np.s_[16*i:16*i+16,16*j:16*j+16]
                a[sl] += u
                b[sl] += v
        yield a,b


def norm(a,b):
    return sum(int(x)**2-int(x)*int(y)+int(y)**2 for x,y in zip(a.flat,b.flat))


def full_rank(a,b,p):
    root = next(k for k in range(2,p) if (k*k+k+1)%p==0)
    m = (a+root*b)%p
    for j in range(len(m)):
        nz = np.flatnonzero(m[j:,j])
        if not len(nz):
            return False
        k = j+int(nz[0])
        m[[j,k]] = m[[k,j]]
        factors = m[j+1:,j]*pow(int(m[j,j]),-1,p)%p
        m[j+1:,j:] = (m[j+1:,j:]-factors[:,None]*m[j,j:])%p
    return True


def audit_table(path, *, show_cuts=False):
    z = np.loadtxt(path,dtype=np.int64).reshape(256,9,2)
    assert np.max(np.abs(z)) < 1000
    n = norm(z[:,:,0],z[:,:,1])
    purities = []
    for side in combinations(range(8),4):
        if 0 not in side:
            continue
        total = gram = 0
        for a,b in blocks(side,z):
            assert full_rank(a,b,1009) or full_rank(a,b,2017)
            total += norm(a,b)
            # (a+bw)(a+bw)^* with conjugate w=-1-w.
            ab = a @ b.T
            c = a @ a.T + b @ b.T - ab
            d = ab.T-ab
            gram += norm(c,d)
        assert total == 81*n
        purity = Fraction(gram,total*total)
        purities.append(purity)
        if show_cuts:
            print(''.join(map(str,side)),purity)
    return n, purities


def main():
    n, purities = audit_table(HERE/'trit_opt_coefficients.txt', show_cuts=True)
    assert all(Fraction(1,1296)<p<Fraction(1,852) for p in purities)
    assert n == 9001455
    assert max(purities) == Fraction(7701728378231,6563121561479025)
    print('N',n,'min',min(purities),'max',max(purities),'reciprocal',float(1/max(purities)))


if __name__ == '__main__':
    main()
