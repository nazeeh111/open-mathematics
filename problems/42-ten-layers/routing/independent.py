"""Independent forward check of each family of routes and slot packings."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from basis import bad, require


@lru_cache(12)
def natural(n, l, labels):
    # Iterate the central bits first, with distinct indices for each
    # allowed setting of the added positions. Do not reflect the words.
    data = []
    for core in range(256):
        for extra in range(1 << len(labels)):
            for i, mask in enumerate(labels):
                if extra >> i & 1 and mask & (255-core if i < l else core):
                    break
            else:
                x = core << l
                for i in range(len(labels)):
                    bit = (extra >> i & 1) ^ int(i >= l)
                    x |= bit << (l-1-i if i < l else i+8)
                data.append(x)
    cols = [sum(1 << j for j, x in enumerate(data) if x >> i & 1) for i in range(n)]
    return cols, (1 << len(data))-1


def forward(rows, n, v, cube, sign):
    free = [set(range(n)) - {i for pair in row for i in pair} for row in rows]
    dormant = []
    for t, wires in enumerate(free):
        dormant.append([(i, j) for i, j in combinations(sorted(wires), 2)
                        if not (v[t][i] & ~v[t][j])])
    accepted = []
    for t in range(len(rows)):
        data = {}
        for i in sorted(free[t]):
            hit = v[t][i] if sign else cube ^ v[t][i]
            pos = [0]*n
            pos[i] = hit
            for h in range(t+1, len(rows)):
                nxt = pos.copy()
                for a, b in rows[h]:
                    # For fixed gates evaluate both possible old positions,
                    # using the actual AND and OR on the changed input bits.
                    nxt[a] = nxt[b] = 0
                    for j in (a, b):
                        x = v[h][a] ^ (pos[j] if j == a else 0)
                        y = v[h][b] ^ (pos[j] if j == b else 0)
                        nxt[a] |= (x & y) ^ v[h+1][a]
                        nxt[b] |= (x | y) ^ v[h+1][b]
                for a, b in dormant[h]:
                    x = v[h][a] ^ pos[a]
                    y = v[h][b] ^ pos[b]
                    # At most one input differs on a given path. Compute
                    # the two alternatives separately if both are possible.
                    nxt[a] |= (v[h][a] & y) ^ v[h][a]
                    nxt[b] |= (x | v[h][b]) ^ v[h][b]
                pos = nxt
            okay = 0
            for j, domain in enumerate(pos):
                end = v[-1].copy()
                end[j] ^= domain
                okay |= domain & ~bad(end)
            if okay:
                data[i] = (hit, hit & ~okay)
        accepted.append(data)
    return accepted


@lru_cache(12)
def exclude(l, tags, sign):
    n = 8+len(tags)
    v, universe = natural(n, l, tags)
    # The generated cube need not put the all-zero and all-one words at
    # opposite ends of the list. Compute them directly from the columns.
    empty = universe
    for x in v:
        empty &= ~x if sign else x
    require(empty.bit_count() == 1, "extreme test missing")
    active = universe ^ empty
    out = {}
    for mask in range(256):
        if mask.bit_count() not in ((3, 4) if tags else (2, 3)):
            continue
        trial = active
        for i in range(8):
            if mask >> i & 1:
                trial &= ~v[l+i] if sign else v[l+i]
        require(trial, "missing tests for a label")
        out[mask] = trial
    return out


def recompute(case):
    code, l, h, *masks = case
    n = 8+l+h
    tags = tuple(masks)
    v, cube = natural(n, l, tags)
    trace = [v]
    rows = []
    for t in range(6):
        p = list(map(int, code[t*n:(t+1)*n]))
        require(len(p) == n and all(p[p[i]] == i for i in range(n)), "not a matching")
        rows.append([(i, j) for i, j in enumerate(p) if i < j])
        a = trace[-1]
        trace.append([a[i] & a[j] if i < j else a[i] | a[j] for i, j in enumerate(p)])
    require(not bad(trace[-1]), "invalid circuit")
    paths = set()
    for sign in (1, 0):
        avail = forward(rows, n, trace, cube, sign)
        # Propagate a family of possible histories and remaining tests
        # through all six rows, in physical coordinates.
        for mask, tests in exclude(l, tags, sign).items():
            states = [((), tests)]
            for t, contacts in enumerate(avail):
                for p, left in tuple(states):
                    for i, (hit, fail) in contacts.items():
                        if left & hit and not left & fail:
                            states.append((p+((t, i),), left & ~hit))
            for p, left in states:
                if not left:
                    paths.add((sign, mask, p))
    return paths


def multisets(entries):
    # A binary integer holds all slot charges in separate 10-bit fields.
    # Rescale to a capacity of 32 per field. Any group of at most six
    # routes costs at most 192 at any slot.
    masks = defaultdict(set)
    for s, label, marks in entries:
        masks[s, marks].add(label)
    keys = list(masks)
    costs = []
    slots = {}
    for _, marks in keys:
        price = 0
        for j, (t, i) in enumerate(marks):
            unit = slots.setdefault((t, i), 1 << (10*len(slots)))
            price += unit << (5+j-t)
        costs.append(price)
    unit = sum(slots.values())
    result = defaultdict(set)
    counts = set()
    for k in range(6, 0, -1):
        solutions = 0
        for indexes in combinations_with_replacement(range(len(keys)), k):
            use = sum(costs[i] for i in indexes)
            if ((32+512)*unit-use) & (512*unit) != 512*unit:
                continue
            solutions += 1
            if k < 6:
                return k, 0, set(), {}
            counts.add(sum(keys[i][0] for i in indexes))
            for i in indexes:
                result[keys[i][0]].update(masks[keys[i]])
        if solutions:
            return k, solutions, counts, result
    return 0, 0, set(), {}
