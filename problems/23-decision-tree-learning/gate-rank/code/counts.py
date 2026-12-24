"""An increasing gate on arbitrary bits and one interchangeable class.

With k named slots (the low bits) and m interchangeable slots, the gate is
specified by 2**k thresholds in 0..m+1. No full table on k+m bits is used.
"""
from dataclasses import dataclass
from itertools import combinations

from trees import bits, demand


@dataclass(frozen=True, slots=True)
class CountTable:
    limits: tuple
    common: int

    @property
    def k(self):
        return len(self.limits).bit_length()-1

    def __call__(self, x):
        return (x >> self.k).bit_count() >= self.limits[x & (len(self.limits)-1)]

    def checked(self, arity):
        k, m = self.k, self.common
        demand(len(self.limits) == 1 << k and arity == k+m and m >= 0, 'count dimensions')
        for x, u in enumerate(self.limits):
            demand(0 <= u <= m+1 and all(self.limits[x ^ i] >= u for i in bits(x)),
                   'nonmonotone threshold table')

    def patterns(self, label):
        """Enumerate the minimal certificate patterns on the gate's slots."""
        k, m = self.k, self.common
        named = (1 << k)-1

        def need(s):
            if label:
                return self.limits[s]
            return m+1-self.limits[named ^ s]

        for s in range(1 << k):
            q = need(s)
            if q <= m and all(need(s ^ i) > q for i in bits(s)):
                for slots in combinations(range(k, k+m), q):
                    yield s | sum(1 << j for j in slots)

    def reduced(self, children):
        """Pin Boolean constants and delete dummy slots. Return slots and table."""
        self.checked(len(children))
        k = self.k
        pinned = sum(1 << j for j in range(k) if children[j] is True)
        named = [j for j in range(k) if not isinstance(children[j], bool)]
        offset = sum(x is True for x in children[k:])
        pool = [x for x in children[k:] if not isinstance(x, bool)]
        m = len(pool)

        def limit(x, keys):
            mask = pinned | sum(1 << j for r, j in enumerate(keys) if x >> r & 1)
            return min(m+1, max(0, self.limits[mask] - offset))

        values = tuple(limit(x, named) for x in range(1 << len(named)))
        keep = [j for r, j in enumerate(named)
                if any(v != values[x ^ (1 << r)] for x, v in enumerate(values))]
        out = tuple(limit(x, keep) for x in range(1 << len(keep)))
        if all(v in (0, m+1) for v in out):
            pool = []
            out = tuple(int(v > 0) for v in out)
        return tuple(children[j] for j in keep) + tuple(pool), CountTable(out, len(pool))


def interpolate(area, anchor, seen, limit, ask, section_oracle, stats):
    """Fit the sampled rows. All variable indices here are singleton masks."""
    unusual = 0
    while True:
        common = area ^ unusual
        slots = tuple(bits(common))
        prefix = [0]
        for i in slots:
            prefix.append(prefix[-1] | i)
        for z in seen:
            original = ask(anchor | z)
            ordered = (z & unusual) | prefix[(z & common).bit_count()]
            if z == ordered or ask(anchor | ordered) == original:
                continue
            # A value-changing transposition refutes full symmetry on this pool.
            y = z
            for i, j in zip(bits(z & ~ordered), bits(ordered & ~z)):
                y ^= i | j
                if ask(anchor | y) != original:
                    unusual |= i | j
                    if stats is not None:
                        stats['swaps'] = stats.get('swaps', 0) + 1
                    break
            else:
                raise ValueError('missing change between distinct endpoints')
            if unusual.bit_count() > 2*limit:
                return None
            break
        else:
            break

    # Only this phase enumerates the named assignments. Every section request
    # not already certified is charged to a distinct prime of the true section.
    inspect = section_oracle(area, anchor, ask)
    special = tuple(bits(unusual))
    thresholds = []
    for z in range(1 << len(special)):
        fixed = sum(i for j, i in enumerate(special) if z >> j & 1)
        lo, hi = 0, len(slots)+1
        while lo < hi:
            mid = (lo+hi)//2
            if inspect(fixed | prefix[mid]):
                hi = mid
            else:
                lo = mid+1
        thresholds.append(lo)
    return special + slots, CountTable(tuple(thresholds), len(slots))
