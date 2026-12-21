"""Necessary contact tests on the active part of a central sorter."""
from collections import Counter
from math import comb, factorial
from itertools import combinations
from centres import bad, decode, inputs, require, step
from diagrams import openings


def possible(rows, m, sign):
    """Masks for a one-token loss, allowing any dormant internal gate.

    Return one (slot, occupied mask, bad mask) list per time and per sign.
    Bits inside masks index words on the central wires alone.
    """
    P = rows if sign else tuple(tuple((m-1-j, m-1-i) for i, j in r) for r in rows)
    by_time = [inputs(m)]
    for row in P:
        by_time.append(step(by_time[-1], row))
    require(not bad(by_time[-1]), "not a centre")
    # At the output only removal of the leftmost one preserves sortedness.
    v = by_time[-1]
    okay = [y & ~(v[i-1] if i else 0) for i, y in enumerate(v)]
    slots = [None]*len(rows)
    for t in reversed(range(len(P))):
        w = by_time[t]
        row = P[t]
        free = sorted(set(range(m)) - {i for g in row for i in g})
        slots[t] = tuple((i if sign else m-1-i, w[i], w[i] & ~okay[i])
                         for i in free if okay[i])
        prev = okay.copy()
        for i, j in row:
            # A loss at a double one flips the low output, otherwise the high.
            good = okay[i] | (okay[j] & ~(w[i] & w[j]))
            prev[i] = w[i] & good
            prev[j] = w[j] & good
        for i, j in combinations(free, 2):
            if not w[i] & ~w[j]:
                # The unknown gate could send a deficit from j to i.
                prev[j] |= okay[i]
        okay = prev
    return slots


def routes(rows, m):
    """All possible effective paths, dropping the two-neighbour labels."""
    d = len(rows)
    out = []
    for sign in (0, 1):
        slots = possible(rows, m, sign)
        later = [0]*(d+1)
        for t in reversed(range(d)):
            later[t] = later[t+1]
            for _, hit, reject in slots[t]:
                later[t] |= hit & ~reject
        paths = set()

        def rec(t, words, path):
            if not words:
                paths.add(path)
                return
            if words & ~later[t]:
                return
            rec(t+1, words, path)
            for i, hit, reject in slots[t]:
                if words & hit and not words & reject:
                    rec(t+1, words & ~hit, path+((t, i),))

        for x, y in combinations(inputs(m), 2):
            rec(0, ((1 << (1 << m))-2) & ~(x | y), ())
        out.extend((sign, p, ()) for p in sorted(paths))
    return out


def packing(paths, stop):
    """Maximum number of paths, allowing repetitions, clipped at stop.

    Only the capacity at each contact slot is used here. Paths sharing
    a slot are charged separately, even for identical paths.
    """
    slots = Counter()
    costs = [[((t, i), 1 << r, 1 << t) for r, (t, i) in enumerate(path)]
             for _, path, _ in paths]

    def rec(lo, n):
        best = n
        if n == stop:
            return n
        for i in range(lo, len(costs)):
            if any(slots[s]+c > b for s, c, b in costs[i]):
                continue
            for s, c, _ in costs[i]:
                slots[s] += c
            best = max(best, rec(i, n+1))
            for s, c, _ in costs[i]:
                slots[s] -= c
            if best == stop:
                break
        return best

    return rec(0, 0)


def capacity(rows, m):
    paths = routes(rows, m)
    return len(paths), packing(paths, m-1)


def read(lines):
    it = iter(lines)
    out = {}
    for prefix, multiplicity in openings(9):
        require(next(it).strip() == "opening "+prefix, "missing opening")
        group = set()
        for row in it:
            code = row.strip()
            if code.startswith("end "):
                require(code == f"end {len(group)}", "count mismatch")
                break
            require(len(code) == 45 and code not in group, "bad core")
            group.add(code)
        else:
            raise ValueError("missing terminator")
        out[prefix] = (group, multiplicity)
    require(next(it, None) is None, "extra openings")
    return out


def audit(data):
    result = Counter()
    size = Counter()
    profiles = 0
    for prefix, (extensions, mult) in data.items():
        for suffix in sorted(extensions):
            rows = decode(prefix+suffix, 9)
            size[sum(map(len, rows))] += 1
            n, k = capacity(rows, 9)
            result[k] += 1
            profiles += n
            require(k < 8, "eight exterior pulses have not been excluded")
    print("Nine-wire openings", len(data), "active centres", sum(size.values()),
          sorted(size.items()), "paths", profiles, "capacities", sorted(result.items()), flush=True)
    return size, profiles, result

def populations(data):
    """Recover labelled circuit counts by opening multiplicity and inert matchings."""
    openings_by_size = Counter()
    active_by_size = Counter()
    active = Counter()
    all_timed = Counter()
    for prefix, (suffixes, orbit) in data.items():
        p = len(decode(prefix, 9)[0])
        openings_by_size[p] += 1
        active_by_size[p] += len(suffixes)
        factor = comb(9, 2*p)*factorial(2*p)//(2**p*factorial(p))*orbit
        for word in suffixes:
            ways = 1
            v = inputs(9)
            for row in decode(prefix+word, 9):
                fixed = {i for edge in row for i in edge}
                for i, j in row:
                    require(v[i] & ~v[j], "erased gate present in active enumeration")

                def fill(free):
                    if not free:
                        return 1
                    i = free[0]
                    return fill(free[1:]) + sum(fill(free[1:q]+free[q+1:])
                                                for q, j in enumerate(free[1:], 1)
                                                if not v[i] & ~v[j])

                ways *= fill(tuple(i for i in range(9) if i not in fixed))
                v = step(v, row)
            active[p] += factor
            all_timed[p] += factor*ways
    values = [[c[p] for p in range(5)] for c in
              (openings_by_size, active_by_size, active, all_timed)]
    print("Opening counts and labelled populations", values, flush=True)
    require(values == [[5, 15, 55, 112, 113], [0, 0, 0, 68, 7768],
                       [0, 0, 0, 1360800, 109068120], [0, 0, 0, 3674160, 611804340]],
            "different labelled populations")
    return sum(active.values()), sum(all_timed.values())
