"""Exhaust the three comparison runs for pairs on formal data words.

The test allows all touched sets, even ones a reference tree cannot reach.
For a run begun at a two-input endpoint it also checks later, narrower
intervals at which the same adaptive rule can be resumed.
"""
from collections import Counter
from functools import cache
import json

from learner import bits, demand
from census import tables


def check(n):
    full = (1 << n)-1
    words = tuple(range(1 << n))
    last = (1 << len(words))-1

    @cache
    def pivotal(t, x):
        return sum(i for i in bits(full) if (t >> x ^ t >> (x ^ i)) & 1)

    @cache
    def support(t):
        return sum(i for i in bits(full) if any(pivotal(t,x) & i for x in words))

    profiles = [t for t in tables(n) if support(t).bit_count() <= 2]
    out = Counter()
    middle = {}
    for l in profiles:
        for u in profiles:
            if l & ~u:
                continue
            fam = [g for g in profiles if not (l & ~g or g & ~u)]
            cover = any(all(not support(g) & ~support(h) for g in fam) for h in fam)
            out['intervals'] += 1
            if cover:
                out['immediate'] += 1
            else:
                middle[l,u] = fam

    def forced(l, u, g, x, pair=0, first=0):
        # x is the whole fictitious vector, including a choice of order
        # for the first two positions of pair. When only one was read
        # its identity must agree with the specified order.
        demand((l ^ u) >> x & 1, 'not distinguishing')
        out['policies'] += 1
        for s in words:
            if pair and (s & pair) and not (s & first):
                continue
            missing = support(g) & ~s
            demand(any(not ((x ^ y) & s or missing & ~pivotal(g,y)) for y in words),
                   'not chargeable on the maximizing completion')
            out['prefixes'] += 1

    def adaptive(l, u, g, dual):
        # For an AND the first position of g and all exterior positions
        # are one. The second position is zero. Complement for an OR.
        s = support(g)
        demand(s.bit_count() == 2, 'adaptive run needs a pair')
        for i in bits(s):
            x = (s ^ i) if dual else (full ^ s ^ i)
            forced(l,u,g,x,s,i)

    for (l,u), fam in middle.items():
        out['open'] += 1
        if l and u != last:
            demand(support(l).bit_count() == support(u).bit_count() == 2 and
                   (support(l) & support(u)).bit_count() == 1, 'new endpoint types')
            demand(4*l.bit_count() == len(words) and 4*u.bit_count() == 3*len(words),
                   'noncanonical endpoints')
            demand(all(g in (l,u) or support(g) == support(l) & support(u) for g in fam),
                   'unexpected intermediate support')
            adaptive(l,u,l,False)
            adaptive(l,u,u,True)
            out['mixed'] += 1
            continue
        for g in fam:
            # Treat every member as a potential maximum, even if actual
            # integer weights would make that impossible.
            if not l and u == last:
                forced(l,u,g,full if 2*g.bit_count() <= len(words) else 0)
                continue
            dual = not l
            extreme = u if dual else l
            if support(g).bit_count() != 2 or (4*g.bit_count() !=
                                                (3 if dual else 1)*len(words)):
                forced(l,u,g,full if dual else 0)
                continue
            demand(g == extreme, 'two asymmetric runs on the same side')
            adaptive(l,u,g,dual)
            out['started'] += 1
            for a,b in middle:
                if (l & ~a or b & ~u) or (l,u) == (a,b):
                    continue
                if not a or b == last:
                    # The asymmetric pair can give way to a projection
                    # against the same constant. Only a constant run
                    # is then needed. No later mixed interval is possible.
                    h = b if dual else a
                    demand(support(h).bit_count() == 1, 'new asymmetric pair')
                    demand(not any(c and d != last and not (a & ~c or d & ~b)
                                   for c,d in middle), 'projection to mixed interval')
                    out['retired'] += 1
                    continue
                demand(g in (a,b), 'lost the started endpoint')
                adaptive(a,b,g,dual)
                out['resumptions'] += 1
    if n >= 3:
        demand(out['resumptions'] == 2*out['mixed'] and out['mixed'], 'missing switch')
    return dict(n=n, profiles=len(profiles), **out)


if __name__ == '__main__':
    print(json.dumps([check(n) for n in range(2,6)], sort_keys=True, indent=2))
