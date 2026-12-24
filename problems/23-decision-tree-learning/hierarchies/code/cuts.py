"""The two local inequalities, tested without a circuit representation."""
from collections import Counter
import json
from optimum import bits, full, optimum, require
from structure import tables


def check(m, amax):
    # Logical gate on a+1 variables. Its last variable dominates the others.
    cand = list(tables(m))
    stats = Counter()
    for a in range(1, amax+1):
        for h in tables(a):
            j = optimum(a,h)
            if not j.v:
                continue
            for t in cand:
                lo = t & full(m-1)
                hi = t >> (1 << (m-1))
                if lo == hi:
                    continue
                if any(not (hi >> (v ^ b) & 1)
                       for v in range(1 << (m-1)) if (lo >> v) & 1
                       for b in bits(v)):
                    continue
                both = [optimum(m-1,u) for u in (lo,hi)]
                f = sum((hi if (h >> x) & 1 else lo) << (x << (m-1)) for x in range(1 << a))
                o = optimum(a+m-1, f)
                stats["cases"] += 1
                require(o.v >= j.v*max(1, both[0].v+both[1].v))
                if o.v == j.v*max(1,both[0].v+both[1].v):
                    stats["equal"] += 1
                for b,q in enumerate(both):
                    if not q.v or j[b+3] == 1:
                        continue
                    stats["cut"] += 1
                    if not (o.v >= q[b+3] and o[b+3] >= 2*q.v):
                        raise ValueError(("cut", m, a, hex(t), hex(h), hex(f), b, j, both, o))
                    stats["large"] += int(o.v < 2*q.v)
    return stats


if __name__ == "__main__":
    print(json.dumps({i: check(i, a) for i, a in [(2, 4), (3, 4), (4, 4), (5, 3)]},
                     sort_keys=True, indent=2))
