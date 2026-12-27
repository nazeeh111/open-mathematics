"""Exhaust a necessary condition on transcripts of any reference tree.

Give each fake data word every possible prefix of queried data positions.
A safe prefix has a completion using one of the two extremes or the
eventual profile, forcing all outstanding essential bits by pivotality.
A bad family would require pairwise consistent query histories. We even
allow more histories than an actual strategy can generate.
"""
from collections import Counter
from functools import cache
from itertools import product
import json

from learner import bits, demand, submasks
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

    def choose(l, u):
        if not l and u == last:
            return [0, full]
        if u == last:
            return [0] + (list(bits(support(l))) if 4*l.bit_count() == len(words) else [])
        if not l:
            return [full] + ([full ^ i for i in bits(support(u))]
                             if 4*u.bit_count() == 3*len(words) else [])
        shared = support(l) & support(u)
        demand(shared, 'disjoint endpoints')
        a = shared & -shared
        return ([a] if support(l) != a else []) + (
            [full ^ a] if support(u) != a else [])

    def still_bad(s, x, g, l, u):
        remaining = support(g) & ~s
        if not remaining:
            return False
        # Slots in the prefix are charged. Extend the rest freely.
        return not any(not remaining & ~pivotal(t,z)
                       for z in words if not (z ^ x) & s
                       for t in {g, l, u})

    def impossible(x, y, s, r):
        # Unless a common probe gave different replies the shorter
        # prefix can have only a subset of the other's data positions.
        return bool(s & ~r and r & ~s and not (s & r & (x ^ y)))

    for l in profiles:
        for u in profiles:
            if l == u or l & ~u:
                continue
            width, rem = divmod(4*(u.bit_count()-l.bit_count()), len(words))
            fakes = choose(l,u)
            demand(rem == 0 and 1 <= width <= 4, 'nonintegral interval')
            demand(1 <= len(fakes) <= (0,1,2,3,2)[width], 'excess simulations')
            demand(all((u ^ l) >> x & 1 for x in fakes), 'not distinguishing')
            out['width_'+str(width)] += 1
            for g in profiles:
                if l & ~g or g & ~u:
                    continue
                out['triples'] += 1
                bad = []
                for x in fakes:
                    bad.append([s for s in words if still_bad(s, x, g, l, u)])
                    out['prefixes'] += len(words)
                    out['bad_single'] += len(bad[-1])
                out['needs_fork'] += int(all(bad))
                for attempt in product(*bad):
                    out['conflicts'] += 1
                    demand(any(impossible(x, y, s, r)
                               for x, s in zip(fakes, attempt)
                               for y, r in zip(fakes, attempt)), 'potential counterexample')
    demand(out['needs_fork'] == n*(n-1) and out['conflicts'], 'omitted double corner')
    return dict(n=n, profiles=len(profiles), **out)


if __name__ == '__main__':
    print(json.dumps([check(n) for n in range(2,6)], sort_keys=True, indent=2))
