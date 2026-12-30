"""Check the local comparisons and counting estimates of the cyclic-window example."""
from itertools import product
from math import comb, isqrt

from trees import demand
from verify_matroid import emit


def sections(h, b):
    """h is the number of address ones minus 2q."""
    if h == 0:
        return {1: 'J', 6: 'J', 4: 'I'}.get(b % 8, '0')
    return {2: 'J', 7: 'J', 4: 'I'}.get(b % 8, '1')


def gates(row):
    x, y, u, v, h = row
    return x & y & (u | v | h), x | y | (u & v & h)


def local():
    # Raising an I bit changes the deviation. Raising a J bit preserves it.
    links = []
    for b in range(8):
        for i in (0, 1):
            low, high = sections(0, b), sections(1, b+i)
            if low != '0' and high != '1':
                demand(low == high == ('J' if i else 'I'), 'changed window')
                links.append([b, (b+i) % 8, low])
        high = sections(1, -b)
        low = sections(0, b)
        demand(high == ('1' if low == '0' else low), 'complement')
    demand(links == [[1, 2, 'J'], [4, 4, 'I'], [6, 7, 'J']], 'link count')
    live = [set(), set()]
    exposed = 0
    for row in product((0, 1), repeat=5):
        a, b = gates(row)
        demand(a <= b and a + gates(tuple(1-j for j in row))[1] == 1, 'duals')
        x, y, u, v, _ = row
        if u != v:
            for i in (0, 1):
                demand((a,b)[i] == int(x + y + i >= 2), 'majority')
                exposed += 1
        for j, bit in enumerate(row):
            if bit:
                continue
            higher = gates((*row[:j], 1, *row[j+1:]))
            for sign in (0, 1):
                delta = higher[sign] - (a,b)[sign]
                demand(delta in (0,1), 'not increasing')
                if delta:
                    live[sign].add(j)
    demand(all(len(t)==5 for t in live), 'missing variable')
    emit(test='windows', links=links, local_rows=32, exposed=exposed)


def layers(q):
    m, w = 1<<q, 2*q+5
    demand(m > w and comb(2*q+1,q-1) >= m, 'width witness')
    sample = []
    for block, residue in [('I',1), ('J',4)]:
        weight = hit = count = 0
        for b in range(1,isqrt(q)+1):
            if b % 8 != residue:
                continue
            ordinary = comb(2*q-1,q+b) if block=='I' else comb(2*q,q-b)
            selecting = comb(2*q+1,q-b) if block=='I' else comb(2*q,q+b)
            demand(selecting >= 2*m, 'rounding')
            total = selecting*ordinary
            lower = (m//2)*(selecting//m)*ordinary
            demand(4*lower >= total, 'insufficient leading positions')
            weight += total
            hit += lower
            count += 1
        demand(count>0 and weight<=1<<(4*q), 'event count')
        # A coarse check on the selected examples only, independent of asymptotics.
        demand(q*(1024*hit)**2 >= 1<<(8*q), 'event probability')
        sample.append([block,count,hit.bit_length()])
    emit(test='layers', q=q, width=w, single_charge=4*q+1,
         witness=6*q+6, count_denominator_exponent=4*q, counts=sample)


if __name__ == '__main__':
    local()
    for q in (16,25,64,128,256,400,1024):
        layers(q)
