"""Construct the matrices of the converse and test aperiodic array lags.

This file does not use search records for the lags. It reads only the
three signed rows of the small catalog used in the digit construction.
"""
from csv import DictReader
from itertools import product, permutations
from math import prod, gcd
from pathlib import Path


def digits():
    with (Path(__file__).resolve().parents[1]/'ternary'/'pairs.tsv').open() as f:
        data = list(DictReader(f, delimiter='\t'))
    matrices = {2: [[((1,1),0),((-1,1),1)], [((-1,1),1),((1,1),0)]]}
    # At each position, store the two possible signs and selected column.
    for i,d in ((1,10),(9,20),(12,26)):
        seed = data[i-1]
        first, second = seed['row1'], seed['row2']
        mats = []
        for flip,neg,alt in product(range(8), (1,-1), (1,-1)):
            row = [first,second][::(-1 if flip&4 else 1)]
            a = row[0][::-1] if flip&2 else row[0]
            b = row[1][::-1] if flip&1 else row[1]
            for r in range(1,d//(len(a)-1)+1):
                for s in range(1,d-r*(len(a)-1)):
                    if gcd(r,s)!=1:
                        continue
                    terms = {}
                    for j,line in enumerate((a,b)):
                        for t,c in enumerate(line):
                            if c!='0':
                                terms[s*j+t*r] = (j, (1 if c=='+' else -1)*alt**t*neg**j)
                    if 2*len(terms)!=d:
                        continue
                    D = max(terms)
                    last = d-1-D
                    for x,y in ((0,last),(last,0)):
                        m = [None]*d
                        for k,(j,v) in terms.items():
                            # H(a,b)^t and H(-b#,a#)^t.
                            m[x+k] = (((-1)**j*v,v),0)
                            m[y+D-k] = ((-v,(-1)**j*v),1)
                        if None not in m:
                            mats.append(m)
        assert mats
        matrices[d] = mats
    return matrices


def values(mats, axes, order, last):
    # axes assigns each digit to a coordinate, least significant first.
    shape = tuple(prod(len(mats[j]) for j in seq) for seq in axes)
    assert sorted(j for a in axes for j in a)==list(range(len(mats)))
    assert sorted(order)==list(range(len(mats)))
    ref = {}
    for p in product(*(range(n) for n in shape)):
        d = [0]*len(mats)
        for i,a in zip(p,axes):
            for j in a:
                i,d[j] = divmod(i,len(mats[j]))
            assert i==0
        v = last
        for j in reversed(order):
            a,b = mats[j][d[j]]
            v = (a[0]*v[b],a[1]*v[b])
        ref[p]=v
    return shape, ref


def check(shape, rows, direct=False):
    assert len(rows)==prod(shape)
    assert all(v in (1,-1) for r in rows.values() for v in r)
    if direct:
        for lag in product(*(range(1-n,n) for n in shape)):
            t = 0
            for k,(a,b) in rows.items():
                x = tuple(i+j for i,j in zip(k,lag))
                c,d = rows.get(x,(0,0))
                t += a*c+b*d
            assert t == (0 if any(lag) else 2*len(rows))
    # Independent polynomial evaluation. Distinct differences map
    # injectively to exponents. Their coefficients are strictly smaller
    # in modulus than the evaluation base, so the lowest nonzero lag
    # coefficient cannot disappear in this integer equality.
    def place(p):
        k = 0
        for i,n in zip(p,shape):
            k = k*(2*n-1)+i
        return k
    s = (2*len(rows)).bit_length()
    D = place(tuple(i-1 for i in shape))
    total = 0
    for j in (0,1):
        a = sum(v[j]<<(s*place(p)) for p,v in rows.items())
        b = sum(v[j]<<(s*(D-place(p))) for p,v in rows.items())
        total += a*b
    assert total == (2*len(rows))<<(s*D)


def main():
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    m = digits()
    print('individual digits', {k:len(v) for k,v in m.items()})
    n=0
    for size,options in m.items():
        for a in options:
            for last in product((1,-1),repeat=2):
                check(*values([a],[[0]],[0],last),direct=True)
                n+=1
    print('all single digits and terminal signs',n)
    counts = [0,0,0,0]
    for sizes in [(a,b) for a,b in product(m,repeat=2)]+[(2,10,2),(2,2,26),(20,2,10)]:
        mats = [m[d][(j+1)%len(m[d])] for j,d in enumerate(sizes)]
        for axis in permutations(range(len(sizes))):
            for bits in range(1<<(len(sizes)-1)):
                axes=[[axis[0]]]
                for j,t in enumerate(axis[1:]):
                    if bits>>j&1:
                        axes.append([])
                    axes[-1].append(t)
                for order in permutations(range(len(sizes))):
                    shape,rows = values(mats,axes,order,(1,-1))
                    check(shape,rows,prod(shape)<=40)
                    counts[len(shape)] += 1
    print('multi-digit arrays by dimension',counts[1:])
    shape,rows = values([m[10][0],m[2][0]],[[0],[1]],[1,0],(1,1))
    a,b=rows[0,0]
    rows[0,0]=(-a,b)
    for literal in (False,True):
        try:
            check(shape,rows,literal)
        except AssertionError:
            continue
        raise AssertionError('corrupted pair accepted')
    print('one-sign change rejected by both tests')


if __name__=='__main__':
    main()
