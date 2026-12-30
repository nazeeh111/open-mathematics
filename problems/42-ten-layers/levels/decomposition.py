"""Exact completion after recording whole levels at all cuts.

The input to Layout is an observation, not a partial gate list. The
optional edges and the compulsory matching are inferred from that data.
No bound is imposed on the number of comparisons. Wire indices are
zero based inside the implementation.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from observations import columns, levels, step, transcript, visible


def sites(row):
    return {i for pair in row for i in pair}


def matching(row):
    return len(sites(row)) == 2 * len(row)


def merged(x, y):
    row = tuple(sorted(x + y))
    if not matching(row):
        raise ValueError("competing gates")
    return row


def packings(edges):
    """All submatchings, trying larger ones first."""
    rows = [()]
    for edge in edges:
        a, b = edge
        rows.extend([r + (edge,) for r in rows if not ({a, b} & sites(r))])
    return sorted(rows, key=lambda r: -len(r))


def block_product(choices, before=()):
    if len(before) == len(choices):
        yield before
        return
    for row in choices[len(before)]:
        yield from block_product(choices, before + (row,))


def observed(n, levels_seen, network):
    bits = columns(n)
    masks = levels(bits)
    keys = sorted(set(levels_seen) | {0, n})
    return Layout(n, keys, transcript(bits, network, sum(masks[k] for k in keys)))


class Layout:
    def __init__(self, n, keys, cuts):
        self.n, self.keys, self.cuts = n, tuple(keys), cuts
        self.d = len(cuts) - 1
        assert self.keys == tuple(sorted(set(keys)))
        assert self.keys[0] == 0 and self.keys[-1] == n
        self.bits = columns(n)
        self.masks = levels(self.bits)
        self.domain = sum(self.masks[k] for k in keys)
        assert tuple(w & self.domain for w in self.bits) == cuts[0]
        self.forced = visible(cuts)
        assert transcript(self.bits, self.forced, self.domain) == cuts
        self.gaps = tuple((a, b) for a, b in zip(self.keys, self.keys[1:]) if b > a + 1)
        self.local = {r: [] for r in self.gaps}
        self.shared = []
        self.never = []
        for forced, before in zip(self.forced, cuts):
            held = sites(forced)
            high = [max(k for k in keys if self.masks[k] & c) for c in before]
            low = [min(k for k in keys if self.masks[k] & ~c) for c in before]
            shared, never = [], []
            group = {gap: [] for gap in self.gaps}
            for i, j in combinations(range(n), 2):
                if i in held or j in held or before[i] & ~before[j]:
                    continue
                ends = high[i], low[j]
                if high[i] >= low[j]:
                    shared.append((i, j))
                elif ends in group:
                    group[ends].append((i, j))
                else:
                    never.append((i, j))
            self.shared.append(tuple(shared))
            self.never.append(tuple(never))
            use = Counter()
            for gap, row in group.items():
                self.local[gap].append(tuple(row))
                use.update(sites(row))
            assert all(k <= 2 for k in use.values())

    def signature(self):
        compulsory = tuple(map(len, self.forced))
        coupling = tuple(map(len, self.shared))
        optional = tuple(sum(len(self.local[g][t]) for g in self.gaps)
                         for t in range(self.d))
        return compulsory, coupling, optional

    def project(self, network):
        return transcript(self.bits, network, self.domain)

    def allowed(self, network):
        """Full syntax for a realization, including always idle pairs."""
        if len(network) != self.d:
            return False
        for t, row in enumerate(network):
            if not matching(row):
                return False
            mandatory = set(self.forced[t])
            choices = set(self.shared[t] + self.never[t])
            for r in self.gaps:
                choices.update(self.local[r][t])
            if not mandatory <= set(row) <= mandatory | choices:
                return False
        return True


def solve(layout, stats=None):
    """Find a sorter with the given observation, or exhaust that family."""
    counter = Counter() if stats is None else stats
    n, d = layout.n, layout.d
    last = layout.cuts[-1]
    if any(x & ~y for x, y in zip(last, last[1:])):
        counter["boundary"] += 1
        return None
    # Edges inert everywhere may be absent. Retain every chosen shared
    # edge even if it happens to be inert in the prescribed subnetwork.
    rows = [list(reversed(packings(edges))) for edges in layout.shared]
    for shared in block_product(rows):
        counter["common"] += 1
        core = tuple(merged(r, s) for r, s in zip(layout.forced, shared))
        result = combine(layout, core, counter)
        if result is not None:
            assert layout.allowed(result)
            assert layout.project(result) == layout.cuts
            state = layout.bits
            for row in result:
                state = step(state, row)
            assert not any(x & ~y for x, y in zip(state, state[1:]))
            return result
    return None


def combine(layout, core, counter):
    """If two independent solutions use a slot, one must give it up."""
    @lru_cache(maxsize=256)
    def piece(gap, unavailable):
        counter["bands"] += 1
        return inside(layout, gap, core, unavailable, counter)

    def join(bans):
        counter["joins"] += 1
        owner = {}
        net = list(core)
        for k, gap in enumerate(layout.gaps):
            rows = piece(gap, bans[k])
            if rows is None:
                return None
            for t, row in enumerate(rows):
                for i in sorted(sites(row)):
                    key = t, i
                    if key in owner:
                        counter["conflicts"] += 1
                        for p in (k, owner[key]):
                            trial = list(bans)
                            trial[p] = bans[p] | {key}
                            result = join(trial)
                            if result is not None:
                                return result
                        return None
                    owner[key] = k
                net[t] = merged(net[t], row)
        return tuple(net)
    return join([frozenset() for _ in layout.gaps])


def inside(layout, gap, core, unavailable, counter):
    """Optional matchings for a single open interval of zero counts."""
    a, b = gap
    n, d = layout.n, layout.d
    masks = layout.masks
    tests = sum(masks[a + 1:b])
    options = []
    for t, row in enumerate(layout.local[gap]):
        used = sites(core[t])
        options.append(tuple((i, j) for i, j in row
                             if i not in used and j not in used
                             and (t, i) not in unavailable
                             and (t, j) not in unavailable))

    # Relax the future by allowing each bit to take either endpoint of
    # any available pair. An escaping one needs some position >= k,
    # an escaping zero needs some position < k on level k.
    lower = list(range(n))
    upper = list(range(n))
    too_low = [None] * (d + 1)
    too_high = [None] * (d + 1)
    for t in range(d, -1, -1):
        too_low[t] = tuple(sum(masks[max(a + 1, j + 1):b]) for j in upper)
        too_high[t] = tuple(sum(masks[a + 1:min(b, j + 1)]) for j in lower)
        if t:
            lo, hi = lower[:], upper[:]
            for i, j in core[t - 1] + options[t - 1]:
                lo[i], lo[j] = min(lo[i], lower[j]), min(lo[j], lower[i])
                hi[i], hi[j] = max(hi[i], upper[j]), max(hi[j], upper[i])
            lower, upper = lo, hi

    def choose(t, state):
        counter["cuts"] += 1
        for i, x in enumerate(state):
            if x & too_low[t][i] or ~x & too_high[t][i]:
                return None
        if t == d:
            return ()
        exchanging = tuple((i, j) for i, j in options[t]
                           if state[i] & ~state[j])
        after = step(state, core[t])
        for row in packings(exchanging):
            answer = choose(t + 1, step(after, row))
            if answer is not None:
                return (row,) + answer
        return None
    return choose(0, tuple(x & tests for x in layout.bits))
