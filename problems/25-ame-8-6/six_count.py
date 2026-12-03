"""Exact two-copy certificates for stars of separable six-site reductions."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from math import prod
from pathlib import Path
from six_ancilla_moments import polynomial
from split_purity import tensor

HERE = Path(__file__).resolve().parent
SWAP = ((1, 1), (1, -1))


def transform(code, d):
    if code == 's':
        return SWAP
    if code == 'p':
        return ((d, -1), (0, d*d-1))
    if code == 'x':
        return ((1, 0), (-1, d))
    assert code == 'n'
    return ((1, 0), (1, 0))


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def key(t):
    return min(t, tuple(u[::-1] for u in t))


def known(n, t):
    for center, leaves, others in (t, tuple(u[::-1] for u in t)):
        a, b, c, d = add(add(center, leaves), others)
        if b+c+d <= 4:
            return Fraction(1, 2**(c+d)*3**(b+d))
        if (center == (1,0,0,0) and leaves[0] == 1 and others[0] == 0
                and c == 0 and b+d == 6 and d != 3):
            return Fraction(1, 36*2**min(d, 6-d))
    return None


def polynomial_row(n, label, joint_center=False):
    kind = label[0]
    if kind in ('s', 'p', 'x'):
        _, types = label
        modes = [kind*2]*3
        sizes = (1,n,7-n)
    else:
        _, a, b, types = label
        assert {a, b} == {'s', 'p'}
        sizes = (1,1,n-1,7-n)
        if kind == 'h':
            modes = [b+b,b+b,a+'n',a+'n']
            assert all(t[1] == t[3] == 0 for t in types[2:])
        else:
            assert kind == 'local' and all(tuple(t)==(1,0,0,0) for t in types[:2])
            modes = ['nn','nn',a+b,a+b]
    assert [sum(t) for t in types] == list(sizes)
    assert all(len(t)==4 and min(t)>=0 for t in types)
    factors = [polynomial(tuple(t), tensor(transform(m[0],2),transform(m[1],3)))
               for t,m in zip(types,modes)]
    if joint_center:
        assert types[0][1] == types[0][2] == 0 and modes[0][0] == modes[0][1]
        center = transform(modes[0][0], 6)[types[0][3]]
        factors[0] = {(1,0,0,0): center[0], (0,0,0,1): center[1]}
    row = Counter()
    for items in product(*(x.items() for x in factors)):
        u, z = zip(*items)
        inventory = u if len(u) == 3 else (u[0],add(u[1],u[2]),u[3])
        row[key(inventory)] += prod(z)
    return row


def verify(n, weights, joint_center=False):
    combined = Counter()
    for label, weight in weights:
        assert isinstance(weight,int) and weight>0
        for inventory,coeff in polynomial_row(n,label,joint_center).items():
            combined[inventory] += weight*coeff
    bound = Fraction(0)
    for inventory,coeff in combined.items():
        v = known(n, inventory)
        bound += max(0,coeff) if v is None else v*coeff
    assert bound < 0
    print(f'{n} incident pairs: {len(weights)} positive rows; exact upper bound {bound}')


def verify_bit_graph(edges, rows, expected):
    # Purities indexed by subset masks, with bit 0 naming site 0.
    fixed = {s: Fraction(1, 2**s.bit_count()) for s in range(256)
             if s.bit_count() <= 4}
    fixed[255] = Fraction(1, 16)
    for e in edges:
        if any(e & f == 0 for f in edges):
            fixed[255 ^ e] = Fraction(1, 16)
    coeff = Counter()
    for pt, sector, weight in rows:
        assert isinstance(weight,int) and weight > 0 and 0 <= sector < 256
        assert pt in (-1, 0, 255) or pt in edges or 255 ^ pt in edges
        factors = [transform('x' if pt == -1 else 'p' if (pt >> i) & 1 else 's', 2)
                   [(sector >> i) & 1] for i in range(8)]
        for s in range(256):
            coeff[s] += weight * prod(f[(s >> i) & 1] for i,f in enumerate(factors))
    assert all(z == 0 for s,z in coeff.items() if s not in fixed)
    bound = sum(z * fixed[s] for s,z in coeff.items() if s in fixed)
    assert bound == expected < 0
    print(f'Edge masks {edges}: {len(rows)} positive rows sum to {bound}')


if __name__ == '__main__':
    for n, weights in json.loads((HERE/'six_count.json').read_text()).items():
        verify(int(n), weights)
    # Triple (transposed set, sector, weight). Integer multipliers have
    # been cleared against a common denominator of 243.
    rows = [
        (0,231,1782), (0,248,972), (0,250,324), (0,253,972), (0,255,486),
        (5,229,216), (5,250,648), (24,231,162), (24,248,270),
        (24,249,486), (24,250,378), (24,251,378), (24,252,486),
        (24,253,270), (24,254,378), (252,250,16), (252,251,32),
        (252,254,16), (250,252,16), (231,235,4), (231,237,8),
        (231,238,4), (231,243,4), (231,245,8), (231,246,4)]
    verify(4,json.loads((HERE/'six_count_four.json').read_text()), joint_center=True)
    verify_bit_graph((3,5,24), rows, -243)
    path_rows = json.loads((HERE/'six_count_path.json').read_text())
    verify_bit_graph((3,6,12), path_rows, -249318)
