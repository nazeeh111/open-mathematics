"""Tilted scores for all masks containing a threshold and a subset of data."""
from fractions import Fraction
from functools import cache
from json import dumps
from math import comb

from faces import Product, table_score
from shadow import subsets
from trees import bits, demand


def example(w, m, h, z):
    t = (3*h+3)//4
    n = m*w+h
    guard = (1 << h)-1
    full = (1 << n)-1
    groups = tuple(((1 << w)-1) << (h+w*j) for j in range(m))
    def ask(x):
        return int((x & guard).bit_count() >= t or any(x & g == g for g in groups))
    truth = tuple(map(ask, range(1 << n)))

    @cache
    def direct(mask, free, ones):
        if not free & mask:
            return 1 << free.bit_count()
        if truth[ones] == truth[ones | free]:
            return 0
        return min(direct(mask, free ^ i, ones)+direct(mask, free ^ i, ones | i)
                   for i in bits(free))

    tilt = Product([Fraction(1, 2)]*h+[z]*(n-h))
    rows, total, _ = tilt.centers(None, 1 << n)
    count = 0
    coefficient = comb(h-1, t-1)
    smallest = Fraction(1)
    for s in subsets(full ^ guard):
        mask = s | guard
        u = sum(bool(g & mask) for g in groups)
        d = s.bit_count()
        score = tilt.factor(mask)*table_score(mask, ask, rows, total)
        expected = ((2*(1-z))**d * z**(u*w-d) * (1-z**w)**(m-u)
                    * Fraction(2*coefficient, 1 << (h+d)))
        demand(expected == score, 'formula')
        outside = full ^ mask
        raw = 0
        for ext in subsets(outside):
            heads = ext.bit_count()
            leaves = direct(mask, mask, ext)
            demand(leaves in (0, 2*coefficient), 'full leaves')
            raw += leaves*z**heads*(1-z)**(outside.bit_count()-heads)
        demand(score == tilt.factor(mask)*raw/(1 << mask.bit_count()), 'reference')
        smallest = min(smallest, score)
        count += 1

    # Check every node occurrence in the simple sequential comparator.
    nodes = terminal = forgotten = 0
    def rec(seen, path, keep, pins):
        nonlocal nodes, terminal, forgotten
        nodes += 1
        forgotten += int(seen != keep)
        demand(all(truth[(y & ~seen) | path] == truth[(y & ~keep) | pins]
                   for y in range(1 << n)), 'different residual functions')
        if seen & guard != guard:
            nxt = (guard ^ (seen & guard)) & -(guard ^ (seen & guard))
        elif (path & guard).bit_count() >= t:
            terminal += 1
            return
        else:
            for g in groups:
                if g & seen & ~path:
                    continue
                if g & path == g:
                    terminal += 1
                    return
                nxt = (g & ~seen) & -(g & ~seen)
                break
            else:
                terminal += 1
                return
        demand((keep & ~guard).bit_count() <= m+w, 'representative size')
        for b in (0, nxt):
            update = keep | nxt
            vals = pins | b
            if not b and not nxt & guard:
                group = next(g for g in groups if nxt & g)
                update = (update & ~group) | nxt
                vals &= ~group
            rec(seen | nxt, path | b, update, vals)
    rec(0, 0, 0, 0)
    demand(nodes == 2*terminal-1 and terminal <= (1 << h)*(w+1)**m, 'copies')
    print(dumps(dict(w=w, m=m, h=h, z=str(z), t=t, masks=count,
                     least=str(smallest), coefficient=coefficient,
                     occurrences=nodes, leaves=terminal, changed=forgotten),
                sort_keys=True), flush=True)


if __name__ == '__main__':
    example(2, 2, 3, Fraction(1, 2))
    example(3, 1, 4, Fraction(3, 4))
    example(3, 2, 3, Fraction(3, 4))
