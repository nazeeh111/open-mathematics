"""Reproduce finite checks for the two families in marker_targets.py.

The proofs are uniform asymptotic arguments. Finite examples here check
components and conventions, not a finite substitute for a limit.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from math import comb
from random import Random

import marker_targets as mt
from trees import bits, demand
from verify_lookahead import tables
from verify_matroid import emit


def layers(first, stop):
    demand(2 <= first < stop, 'invalid half-open interval')
    counts = Counter()
    for q in range(first, stop):
        for i in range(2*q+1):
            for j in range(2*q+2):
                m = mt.mode(q, i, j)
                opposite = mt.mode(q, 2*q-i, 2*q+1-j)
                if isinstance(m, int):
                    demand(opposite == 1-m, 'constant reflection')
                else:
                    demand(opposite == m and (m != 'I' or i != q), 'live reflection')
                    demand(i+j in (2*q,2*q+1), 'layers')
                    counts[m] += 1
                if j == q+1:
                    demand((m == 1) == (i >= q), 'cutoff on low data')
                for di, dj, changed in ((1,0,'I'),(0,1,'J')):
                    if i+di > 2*q or j+dj > 2*q+1:
                        continue
                    h = mt.mode(q,i+di,j+dj)
                    if h != 1 and m != 0:
                        demand(m == h and m != changed and i+j == 2*q,
                               'incompatible adjacent live rules')
                    counts['edges'] += 1
        full = sum((-1)**i*comb(2*q,i) for i in range(q,2*q+1))
        demand(abs(full) == comb(2*q-1,q-1), 'cutoff coefficient')
    emit(test='count layers', first=first, stop=stop, **counts)


def pairs():
    for length in range(3,15):
        m = 1 << max(1,length//4)
        choices = [(x,y) for y in range(m) for x in range(y)]
        freq = Counter()
        ranks = Counter()
        for z in range(1 << length):
            t = z.bit_count()
            demand(mt.rank(z) == ranks[t], 'colex rank')
            if 2*t != length:
                answer = mt.pair(m,length,z)
                if 2*t < length:
                    demand(answer == choices[ranks[t] % len(choices)], 'uneven deal')
                else:
                    demand(answer == mt.pair(m,length,((1 << length)-1)^z), 'reflection')
                freq[t,answer] += 1
            ranks[t] += 1
        for key,num in freq.items():
            demand(abs(num*len(choices)-ranks[key[0]]) < len(choices), 'rounding')
        emit(test='pair assignment', m=m, length=length, layers=len(ranks),
             selections=sum(freq.values()))

    for q in (64,128,256,1024):
        m = 1 << (q//2)
        for role in ('I','J'):
            num = 0
            pairs = comb(m,2)
            allowed = []
            for b in range(1,q+1):
                if b*b > q or b%8 != (1 if role == 'I' else 4):
                    continue
                ways_i = comb(2*q-int(role == 'I'),q+b)
                ways_j = comb(2*q+int(role == 'I'),q-b)
                demand(mt.mode(q,q+b,q-b) != role, 'moving chooser')
                available = ways_j if role == 'I' else ways_i
                demand(available >= 2*pairs, 'not enough words')
                num += ways_i*ways_j
                allowed.append(b)
            demand(num > 0, 'missing residue')
            emit(test='local central events', q=q, control=role, b=allowed,
                 per_billion=(num*10**9) >> (4*q))


def graph_checks():
    for B in (8,16,32,64,128,256):
        b, t, d, M = mt.graph_parameters(B)
        total = sum(comb(d,j)*(B**(t-j)-1) for j in range(t))
        demand(M == 1 << (d-4) and d <= B and total < 3*M, 'graph estimate')
        demand(2*(8*M-total) > 8*M, 'greedy margin')
        if B <= 16:
            words = [mt.graph(B,i) for i in range(M)]
            demand(len(set(words)) == M and all(w.bit_count() == d for w in words),
                   'graph collisions')
            origin = words[0]
            demand(sum(1 << (x & origin).bit_count() for x in words[1:]) == total,
                   'direct overlap sum')
            for p in range(M):
                for shift in (1,B-1):
                    moved = sum(1 << ((bit.bit_length()-1) ^ shift) for bit in bits(words[p]))
                    demand(moved == words[p ^ shift], 'translation')
            if B == 8:
                cutoff = (1 << (B*d//2))-1
                checks = Counter()
                for z in range(1 << M):
                    high = sum(words[p] for p in range(M) if z >> p & 1)
                    for data in range(1 << M):
                        v = mt.vote_trap(B,high,cutoff,lambda i: data >> i & 1)
                        truth = int(bool(data & z) if z.bit_count() == 1 else z != 0)
                        demand(v == truth, 'unique-term target')
                        demand(not mt.vote_trap(B,high,cutoff-1,lambda _: 1), 'cutoff')
                        checks[v] += 1
                emit(test='graph trap', B=B, cases=sum(checks.values()), ones=checks[1])
        if B == 32:
            demand(total == 81740831, 'overlap sum for first graph')
        emit(test='graph moments', B=B, terms=M, rows=d, sites=B*d, degree=t-1,
             overlap=total, unique_lower=str(F(1,16)-F(total,256*M)))


def moments():
    """Compare the pointwise charge and the identity in the private experiment."""
    for r in range(1,5):
        p = F(1,4)
        ways = checks = 0
        for truth in tables(r):
            masks = []
            for x in range(1 << r):
                mask = sum(1 << i for i in range(r)
                           if (truth >> x ^ truth >> (x ^ (1 << i))) & 1)
                masks.append(mask)
            mean = second = bill = 0
            for x, mask in enumerate(masks):
                U = mask.bit_count()
                mean += U
                second += U**2
                for middle in range(1 << r):
                    Z = (middle & mask).bit_count()
                    amount = F()
                    mass = 3**(r-middle.bit_count())
                    for i in bits(mask):
                        W = 1+sum((middle & ~i & masks[y]).bit_count()
                                  for y in (x,x ^ i))
                        demand(W >= Z, 'missed active slot')
                        if middle & i:
                            amount += F(1,W)
                        bill += mass*W
                    demand(amount <= 1, 'overcharged word')
                    checks += 1
            demand(F(bill,4**r) == mean + 2*p*(second-mean), 'private-data moment')
            ways += 1
        emit(test='inverse weighting', bits=r, functions=ways, words=checks)


def target_checks():
    for q in (2,3):
        length = 4*q+1
        count = 0
        for z in range(1 << length):
            for raw in range(4):
                v = mt.slot(q,z,lambda i: raw >> i & 1)
                dual = mt.slot(q,((1 << length)-1)^z,lambda i: 1-(raw >> i & 1))
                demand(v+dual == 1, 'slot reflection')
                for bit in bits(((1 << length)-1)^z):
                    demand(v <= mt.slot(q,z | bit,lambda i: raw >> i & 1),
                           'slot control monotonicity')
                count += v
        demand(count == 2 << length, 'unbalanced slot')
        emit(test='slot enumeration', q=q, inputs=4 << length, ones=count)

    # Sparse data representation permits the exact q=1024 graph and shared pool.
    # Put all slots on constant layers to test both outcomes of the graph rule.
    q = 1024
    B = 32
    d = mt.graph_parameters(B)[2]
    r = d*B
    height = (1 << (4*q+1))-1
    word = mt.graph(B,0)
    high = [height if word >> i & 1 else 0 for i in range(r)]
    wrong = high.copy()
    wrong[0] = 0
    for controls, ans in ((high,1),(wrong,0)):
        for balance in range(4):
            value = mt.shared(q,32,controls,lambda _: 0,balance)
            reflected = mt.shared(q,32,[height ^ x for x in controls],lambda _: 1,3-balance)
            demand(value+reflected == 1, 'balanced construction')
            demand(balance != 2 or value == ans, 'graph output')
    emit(test='balanced target', q=q, slots=r, data_length_bits=q//2, cases=16)
    rng = Random(20261229)
    for q in (7,13,30):
        length = 4*q+1
        full = (1 << length)-1
        hits = 0
        for _ in range(1000):
            word = rng.getrandbits(length)
            data = rng.getrandbits(1 << (q//2))
            for balance in range(4):
                v = mt.shared(q,1,[word],lambda i: data >> i & 1,balance)
                demand(v+mt.shared(q,1,[full ^ word],lambda i: 1-(data >> i & 1),
                                   3-balance) == 1, 'identity top')
                hits += v
        emit(test='reflected samples', q=q, inputs=4000, ones=hits)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('layers','pairs','graphs','moments','target'))
    parser.add_argument('--first', type=int)
    parser.add_argument('--stop', type=int)
    args = parser.parse_args()
    if args.mode == 'layers':
        layers(2 if args.first is None else args.first,
               65 if args.stop is None else args.stop)
    else:
        demand(args.first is None and args.stop is None, 'unused flags')
        {'pairs': pairs, 'graphs': graph_checks, 'moments': moments,
         'target': target_checks}[args.mode]()
