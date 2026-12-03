"""Recount every attachment and reversal over all labelled cores through order four."""
from itertools import combinations, product
from math import comb
from triangle_drift import cycle_counts


def tournament(order, mask):
    rows = [0] * order
    for bit, (i, j) in enumerate(combinations(range(order), 2)):
        if mask >> bit & 1:
            i, j = j, i
        rows[i] |= 1 << j
    return rows


def change(core, p, q):
    n = len(core)
    rows = [row | ((1 - (p >> i & 1)) << n) | ((1 - (q >> i & 1)) << (n+1))
            for i, row in enumerate(core)] + [p | (1 << (n+1)), q]
    before = sum(cycle_counts(rows))
    rows[n] ^= 1 << (n+1)
    rows[n+1] ^= 1 << n
    return sum(cycle_counts(rows)) - before


for n in range(1, 5):
    maximum = 0
    for mask in range(1 << comb(n, 2)):
        core = tournament(n, mask)
        delta = {(p,q): change(core,p,q) for p,q in product(range(1 << n),repeat=2)}
        for (p,q), value in delta.items():
            assert value == -delta[q,p]
            for i in range(n):
                if not (p >> i & 1):
                    assert delta[p | (1 << i),q] > value
                if q >> i & 1:
                    assert delta[p,q ^ (1 << i)] > value
        maximum = max(maximum, list(delta.values()).count(0))
    print(n, maximum, comb(2*n,n))
    assert maximum <= comb(2*n,n)
