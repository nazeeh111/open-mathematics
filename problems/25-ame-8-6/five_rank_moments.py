"""Exact two-copy moment relaxation for one rank-27 five-trit marginal."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from split_purity import inventories, tensor
from six_ancilla_moments import polynomial

TYPES = list(inventories(5))
LABELS = list(product(TYPES, range(4)))
ANCHOR = None


def canonical(t, k):
    return min((t, k), (t[::-1], 3-k))


def parameters():
    graph = defaultdict(list)

    def relate(x, y, factor):
        # x = y * factor
        graph[x].append((y, 1/F(factor)))
        graph[y].append((x, F(factor)))

    for t, k in LABELS:
        a,b,c,d = t
        x = canonical(t,k)
        bits, trits = c+d, b+d
        if 5-a+k <= 4:
            relate(x, ANCHOR, F(1,2**bits*3**trits*6**k))
        if k == 0 and bits <= 4:
            relate(x,canonical((5-trits,trits,0,0),0),F(1,2**bits))
        if trits == 1:
            relate(x,canonical((5-bits,0,bits,0),k),F(1,3))
        if trits == 4:
            relate(x,canonical((0,5-bits,0,bits),k),F(1,3))
        if k == 0 and (trits,bits) in ((5,0),(0,5)):
            relate(x,ANCHOR,F(1,27 if trits else 32))
    factors = {}
    indices = {}
    for root in [ANCHOR]+sorted(set(canonical(*x) for x in LABELS)):
        if root in factors:
            continue
        component = len(indices)
        indices[root] = component
        factors[root] = (component,F(1))
        stack = [root]
        while stack:
            x = stack.pop()
            for y,ratio in graph[x]:
                value = (component,factors[x][1]*ratio)
                if y in factors:
                    assert factors[y] == value
                else:
                    factors[y] = value
                    stack.append(y)
    return factors,len(indices)


def rows():
    factors,n = parameters()
    for name in ('swap','ppt','support'):
        def matrix(d):
            if name == 'swap':
                return ((1,1),(1,-1))
            if name == 'ppt':
                return ((d,-1),(0,d*d-1))
            return ((1,0),(-1,d))
        joint = tensor(matrix(2),matrix(3))
        for t,k in LABELS:
            left = polynomial(t,joint)
            right = Counter()
            for j in product(range(2),repeat=3):
                w = 1
                for i,s in enumerate(j):
                    w *= matrix(6)[int(i<k)][s]
                right[sum(j)] += w
            r = [F(0)]*n
            for u,c in left.items():
                for j,m in right.items():
                    index,ratio = factors[canonical(u,j)]
                    r[index] += c*m*ratio
            yield (name,t,k),r


def main():
    p = list(map(F, ('1 1/864 1/288 1/972 1/576 1/486 1/648 1/864 '
                     '1/324 1/288 1/972 1/1296 1/216 1/432 1/648 '
                     '1/288 167/116640 563/466560 1/432 1/648').split()))
    factors,n = parameters()
    assert n == len(p)
    for t,k in LABELS:
        i,r = factors[canonical(t,k)]
        value = p[i]*r
        a,b,c,d = t
        assert max(F(1,2**(c+d)*3**(b+d)*6**k),
                   F(1,2**(a+b)*3**(a+c)*6**(3-k))) <= value <= 1
    count = 0
    for (name,t,k),r in rows():
        value = sum(a*b for a,b in zip(r,p))
        assert value >= 0
        if name == 'swap' and (t[1]+t[2]+k)%2:
            assert value == 0
        count += 1
    print(f'{n-1} rational parameters pass {count} two-copy sector tests.')


if __name__ == '__main__':
    main()
