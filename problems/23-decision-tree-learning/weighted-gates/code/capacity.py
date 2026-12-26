"""Price every maximal zero separately, with a local constraint at each minimal one."""
from collections import Counter
from functools import lru_cache
from itertools import product
import json
from math import prod

from coefficients import MENU, combined
from core import bits, require
from laboratory import logical
from optimum import optimum
from prices import width
from structure import tables


@lru_cache(None)
def weights(positive, negative):
    groups = tuple(tuple(tuple(j for j, n in enumerate(negative) if p & n == i)
                         for i in bits(p)) for p in positive)
    require(all(group for row in groups for group in row))
    out = []
    for a in product(range(3), repeat=len(negative)):
        cap = max(sum(max(a[j] for j in group) for group in row) for row in groups)
        if not any(a):
            require(cap == 0)
            continue
        require(cap > 0)
        out.append((a, cap))
    return tuple(out)


def verify(arity, limit):
    count = Counter()
    first = None
    for g in tables(arity):
        active, terms = logical(arity, g)
        if active != (1 << arity)-1:
            continue
        for spec in product(range(len(MENU)), repeat=arity):
            if sum(MENU[i][0] for i in spec) > limit:
                continue
            images, n, _, costs = combined(spec)
            f = sum(((g >> y) & 1) << x for x, y in enumerate(images))
            opt = optimum(n, f)
            for b in (False, True):
                p = tuple(sorted(c for t, c in terms if t != b))
                z = tuple(sorted(c for t, c in terms if t == b))
                u = opt[3+int(b)]
                v = [prod(costs[i.bit_length()-1][3+int(b)] for i in bits(c)) for c in z]
                k = width(terms, not b)
                require(k == max(c.bit_count() for c in p))
                require(sum(v) <= k*u and u <= 2*opt.v)
                count["oriented"] += 1
                count["constant_tight"] += int(sum(v) == k*u)
                count["strict_direction"] += int(u < 2*opt.v)
                better = gain = False
                for w, t in weights(p, z):
                    a = sum(x*y for x, y in zip(w, v))
                    require(a <= t*u)
                    count["priced"] += 1
                    count["priced_tight"] += int(a == t*u)
                    if a > t*max(v) and a*k > sum(v)*t:
                        better = True
                        if a > t*max(max(v), (sum(v)+k-1)//k):
                            gain = True
                        if gain and first is None:
                            first = dict(gate=hex(g), blocks=spec, cost=u, orientation=b,
                                         positive=p, negative=z, products=v,
                                         prices=w, capacity=t, value=a)
                count["improved"] += int(better)
                count["integer_gain"] += int(gain)
    return dict(arity=arity, limit=limit, first=first, **count)


if __name__ == "__main__":
    print(json.dumps([verify(2, 6), verify(3, 7), verify(4, 6)], sort_keys=True, indent=2))
