"""Joint lower bounds for the two images of each first-pair restriction.

The third-layer census on 17 channels uses a dummy vertex, numbered 18
here. We send it to the fixed coordinate in the lifted problem.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations

from filters import canon, network, reflect, representatives
from projections import free, require
from suffix import outputs
from covers import image_after


def diagrams(n):
    """A path on four vertices is allowed in this enumeration."""
    keys = set()
    for key in representatives(n)[0]:
        keys.add(key)
        if "S0" in key:
            continue
        for word in ("01", "10"):
            if any(t.startswith("S") and t[1] != word[0] for t in key):
                continue
            parts = list(key)
            for _ in range(key.count("C01")):
                parts[parts.index("C01")] = "S"+word
                keys.add(tuple(sorted(parts)))
    require(all(reflect(k) in keys for k in keys), "incomplete reflection")
    return sorted(k for k in keys if k <= reflect(k))


def mates(row):
    return {i: j for e in row for i, j in (e, e[::-1])}


def encode(n, first, second):
    """Read the alternating path and cycle strings, raw end first if any."""
    low = {i for i, j in first}
    a, b = mates(first), mates(second)
    seen = set()
    tags = []
    for start in list(free(first, n))+list(free(second, n))+list(range(n)):
        if start in seen:
            continue
        v = start
        if v not in a:
            kind = "H"
            seen.add(v)
            if v not in b:
                tags.append(kind)
                continue
            v = b[v]
        else:
            kind = "S" if v not in b else "C"
        bits = ""
        while v not in seen:
            bits += "0" if v in low else "1"
            seen.add(v)
            v = a[v]
            seen.add(v)
            if v not in b:
                break
            v = b[v]
        tags.append(canon(kind, bits))
    return tuple(sorted(tags))


def align(n, source, target, reflect_bits):
    """Isomorphism of the two colored port graphs, with polarities tracked."""
    def graph(prefix):
        first, second = prefix
        a, b = mates(first), mates(second)
        return [(0 if i not in a else 1 if i < a[i] else -1,
                 a.get(i), b.get(i)) for i in range(n)]

    left, right = graph(source), graph(target)
    polarity = -1 if reflect_bits else 1
    p, used = {}, set()
    for root in range(n):
        if root in p:
            continue
        for v in range(n):
            if v in used:
                continue
            trial, seen = {}, set()
            queue = [(root, v)]
            for i, j in queue:
                if i is None or j is None:
                    if i != j:
                        break
                elif i in trial:
                    if trial[i] != j:
                        break
                elif j in used or j in seen or left[i][0] != polarity*right[j][0]:
                    break
                else:
                    trial[i] = j
                    seen.add(j)
                    queue.extend(zip(left[i][1:], right[j][1:]))
            else:
                p.update(trial)
                used |= seen
                break
        else:
            raise ValueError("no component match")
    require(len(p) == len(used) == n, "incomplete bijection")
    return p


def pin(prefix, i):
    """Pin a minimum port to zero or a maximum port to one.

    Remove the incident edges. The other signal on an erased second gate
    may be routed to the other position. Return the coordinate map too.
    """
    n = 2*len(prefix[0])
    bit = int(any(j == i for _, j in prefix[0]))
    labels = list(range(n))
    for a, b in prefix[1]:
        if i in (a, b) and (a, b)[bit] != i:
            labels[a], labels[b] = labels[b], labels[a]
    reduced = tuple(tuple((a-int(a > i), b-int(b > i)) for a, b in row
                          if i != a and i != b) for row in prefix)
    labels.append(labels.pop(i))
    return reduced, labels, bit


def saturate(n, prefix):
    """Return a saturated-family diagram and the routing for all added gates."""
    first, second = prefix
    a, b = mates(first), mates(second)
    port = list(range(n))
    low = {i for i, j in first}
    high = {j for i, j in first}
    while True:
        available = sorted(set(range(n))-b.keys())
        for i, j in combinations(available, 2):
            if a.get(i) == j:
                continue
            if i not in a or j not in a or (i in low) != (j in low):
                if i in high or j in low:
                    port[i], port[j] = port[j], port[i]
                break
        else:
            for i, j in combinations(available, 2):
                if b.get(a[i]) == a[j]:
                    break
            else:
                return (first, tuple(sorted((u, v) for u, v in b.items() if u < v))), port
        b[i], b[j] = j, i


def projection_key(prefix, i):
    n = 2*len(prefix[0])-1
    smaller, labels, bit = pin(prefix, i)
    bigger, route = saturate(n, smaller)
    tag = encode(n, *bigger)
    key = min(tag, reflect(tag))
    return key, (tag != key, bigger, route, labels, bit)


def transport(key, info):
    reverse, target, route, labels, bit = info
    source = network(key)
    f = align(len(route), source, target, reverse)
    for i, j in source[1]:
        f[i], f[j] = sorted((f[i], f[j]), reverse=reverse)
    order = tuple(labels[route[f[i]]] for i in range(len(route)))+(labels[-1],)
    require(sorted(order) == list(range(len(order))), "bad pin permutation")
    return order


def projected_words(prefix, i):
    n = 2*len(prefix[0])
    bit = int(any(t == i for _, t in prefix[0]))
    V = {x for x in initial(n, prefix[0]) if (x >> i & 1) == bit}
    return image_after(V, prefix[1])


@lru_cache(maxsize=2)
def initial(n, row):
    return outputs(n, (row,))


def lookup(order):
    values = [0]
    for i in order:
        values += [x | 1 << i for x in values]
    return values


@lru_cache(maxsize=80)
def image(key, n):
    return outputs(n, network(key))


def flags(prefix):
    """For each output word, the set of pins that can produce it."""
    n = 2*len(prefix[0])
    low = sum(1 << a for a, b in prefix[0])
    tests = {}
    for word in initial(n, prefix[0]):
        y = word
        for i, j in prefix[1]:
            if (y >> i & 1) and not (y >> j & 1):
                y ^= 1 << i | 1 << j
        # A min pin is allowed at 0, a max pin at 1.
        tests[y] = tests.get(y, 0) | (word ^ low)
    return tests


def verify_transfer(tests, i, key, info, order):
    n = len(order)
    reverse, _, _, _, bit = info
    m = n//2
    left, right = lookup(order[:m]), lookup(order[m:-1])
    mask = ((1 << n)-1 if reverse else 0) ^ ((bit ^ int(reverse)) << order[-1])
    require(all(tests.get((left[x & ((1 << m)-1)] | right[x >> m]) ^ mask, 0) & (1 << i)
                for x in image(key, n-1)), "invalid pin inclusion")


def rename(row, order):
    """Output a partner vector. The last position is the dummy in the source."""
    links = bytearray(len(order))
    for i, j in row:
        a, b = order[i], order[j]
        links[a], links[b] = b, a
    return bytes(links)


def charges(C, row):
    """True projected counts for a full third matching."""
    n = 2*len(C[0])
    return [len(image_after(projected_words(C, i), row)) for i in range(n)]


def paired(profile, first):
    return [(profile[i], profile[j]) for i, j in first]


def levels(pairs, cutoff):
    return (sum(min(p) >= cutoff for p in pairs),
            max(min(p) for p in pairs), min(max(q) for q in zip(*pairs)))

def profiles(prefix, lists):
    """Masks of possible small projections for each matching on the full width."""
    n = 2*len(prefix[0])
    tests = flags(prefix)
    marked = {}
    for i in range(n):
        key, info = projection_key(prefix, i)
        order = transport(key, info)
        verify_transfer(tests, i, key, info, order)
        for row, size in lists[key]:
            label = rename(row, order)
            small = 1 << i if size < 1001 else 0
            marked[label] = marked.get(label, 0) | small | (1 << (i+n))
    return marked


def controls():
    """Direct projection and matching checks before using any large lists."""
    from projections import drop, mark, read
    from third import direct
    for n in (4, 6, 8):
        sorter = read(n)
        require(len(sorter[0])*2 == n, "control needs a perfect first matching")
        values = charges(sorter[:2], sorter[2])
        for e in sorter[0]:
            q = mark(sorter, n, e)
            for i, k in zip(e, (0, n-1)):
                require(values[i] == len(outputs(n-1, drop(q, k)[:3])),
                        "pin disagrees with physical endpoint deletion")
        keys = representatives(n-1)[1]
        tables = {k: direct(n-1, image(k, n-1)) for k in keys}
        for outer in diagrams(n):
            prefix = network(outer)
            tests = flags(prefix)
            for i in range(n):
                k, info = projection_key(prefix, i)
                route = transport(k, info)
                verify_transfer(tests, i, k, info, route)
                actual = direct(n, projected_words(prefix, i))
                for row, v in tables[k].items():
                    completed = row+((free(row, n-1)[0], n-1),)
                    links = rename(completed, route)
                    transported = tuple((j, a) for j, a in enumerate(links) if j < a)
                    require(v <= actual.pop(transported), "pin bound violated")
                require(not actual, "pin matching not covered")
        print(n, "direct projection controls passed", flush=True)


def census(records):
    keys = representatives(17)[1]
    require(len(records) == len(keys) == 609, "incomplete seventeen-wire catalogue")
    lists = {}
    for key, block in zip(keys, records):
        # Restore the missing vertex. It may be paired to any of the other 17.
        lists[key] = [(row+((free(row, 17)[0], 17),), size) for row, size in block.items()]
    outer = diagrams(18)
    require(len(outer) == 500, "wrong number of marked diagrams")
    both, either = Counter(), Counter()
    exceptions = []
    for j, key in enumerate(outer, 1):
        C = network(key)
        by_row = profiles(C, lists)
        for row, mask in by_row.items():
            weak = mask & ((1 << 18)-1)
            if weak:
                count = sum(bool(weak & (1 << a | 1 << b)) for a, b in C[0])
                both[count] += 1
            large = mask >> 18
            worst = max(sum(large >> e[side] & 1 for e in C[0]) for side in (0, 1))
            either[worst] += 1
            if worst == 9:
                matching = tuple((i, a) for i, a in enumerate(row) if i < a)
                pairs = paired(charges(C, matching), C[0])
                require(j == 348 and Counter(pairs) == {(1140, 1140): 8, (800, 800): 1},
                        "incorrect exact recount")
                exceptions.append(levels(pairs, 1001)[2])
        if j % 50 == 0:
            print("Marked filters:", j, "of", len(outer), flush=True)
    print("Potential pairs below 1001 in some direction:", sorted(both.items()), flush=True)
    print("Potential marks below 1045 in one direction:", sorted(either.items()), flush=True)
    print("Recount of possible exceptions:", sorted(exceptions), flush=True)
    return both, either, exceptions


def audit(records):
    from transfer import network as read
    controls()
    for name, expected in (("product", (4, 1045, 1045)), ("balanced3", (6, 1001, 1100))):
        row = read(name, 18, 3)
        values = paired(charges(row[:2], row[2]), row[0])
        require(levels(values, 1001) == expected, "mark extremizer")
        print(name, "projection sizes", values, flush=True)
    both, either, exceptions = census(records)
    require(both == {1: 29720, 2: 10104, 3: 4401, 4: 506, 5: 1704},
            "incorrect union counts")
    require(len(exceptions) == 12 and min(exceptions) >= 1045, "one sign has no large projection")
