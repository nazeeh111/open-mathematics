"""Rational two-copy primal for a fixed six-trit sector of AME(8,6)."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
from split_purity import inventories, tensor


def key(t,k):
    return min((t,k),(t[::-1],2-k))


def fixed(t,k):
    a,b,c,d = t
    if b+c+d+k <= 4:
        return F(1,2**(c+d)*3**(b+d)*6**k)
    if a+b+c+2-k <= 4:
        return fixed(t[::-1],2-k)
    return None


@lru_cache(maxsize=None)
def polynomial(types, transform):
    # Four exponents encoded as separate nibbles; all multiplicities are ≤6.
    coeff = {0:1}
    for n,row in zip(types,transform):
        for _ in range(n):
            nxt = Counter()
            for exponent,coefficient in coeff.items():
                for i,factor in enumerate(row):
                    if factor:
                        nxt[exponent+(1<<(4*i))] += coefficient*factor
            coeff = nxt
    return {tuple((v>>(4*i))&15 for i in range(4)):c for v,c in coeff.items()}


def witness():
    types = tuple(inventories(6))
    pairs = sorted({key(t,k) for t in types for k in range(3)})
    p = {pair: fixed(*pair) for pair in pairs}
    free = [pair for pair in pairs if p[pair] is None]
    values = Path(__file__).with_name('six_ancilla_moments.txt').read_text().split()
    assert len(free) == len(values) == 64
    p.update(zip(free,map(F,values)))
    assert all(0<v<=1 for v in p.values())
    assert p[key((0,6,0,0),0)] == F(7,90)
    return p


def main():
    p = witness()
    types = tuple(inventories(6))
    for kind in ('swap','ppt','support'):
        def matrix(d):
            if kind=='swap':
                return ((1,1),(1,-1))
            if kind=='ppt':
                return ((d,-1),(0,d*d-1))
            return ((1,0),(-1,d))
        joint = tensor(matrix(2),matrix(3))
        for t,k in product(types,range(3)):
            left = polynomial(t,joint)
            right = Counter()
            for a,b in product(range(2),repeat=2):
                right[a+b] += matrix(6)[int(k>0)][a]*matrix(6)[int(k>1)][b]
            value = sum(c*m*p[key(u,j)] for u,c in left.items() for j,m in right.items())
            assert value >= 0
            if kind=='swap' and (t[1]+t[2]+k)%2:
                assert value == 0
    print('64 rational free moments; 756 swap, partial-transpose and exact-support sectors pass at 7/90')


if __name__=='__main__':
    main()
