"""Necessary effective contacts in a six-layer completion."""
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import combinations, combinations_with_replacement
from basis import bad, bits, decode, inputs, require, step


@lru_cache(None)
def labels(n, left, sign, size):
    v = inputs(n)[left:left+8]
    all_tests = (1 << (1 << n))-1
    out = []
    for group in combinations(range(8), size):
        mask = sum(1 << i for i in group)
        eligible = all_tests
        for i in group:
            eligible &= ~v[i] if sign else v[i]
        out.append((mask, eligible))
    return out


def domain(n, left, masks):
    # A low bit may rise only if all its neighbours are ones.
    # A high bit may fall only if all its neighbours are zeroes.
    v = inputs(n)
    tests = (1 << (1 << n))-1
    for i, mask in enumerate(masks):
        for j in bits(mask):
            a, b = (left-1-i, left+j) if i < left else (left+j, 8+i)
            tests &= ~(v[a] & ~v[b])
    return tests


def backward(n, inputs_on_domain, rows):
    # In these coordinates the exterior position holds an extra zero.
    signals = [inputs_on_domain]
    for row in rows:
        for i, j in row:
            require(signals[-1][i] & ~signals[-1][j], "inactive compulsory gate")
        signals.append(step(signals[-1], row))
    out = signals[-1]
    require(not bad(out), "incorrect core")
    good = [v & ~(out[i-1] if i else 0) for i, v in enumerate(out)]
    slots = [None]*6
    for t in reversed(range(6)):
        v, row = signals[t], rows[t]
        idle = sorted(set(range(n)) - {i for p in row for i in p})
        slots[t] = [(i, v[i], v[i] & ~good[i]) for i in idle if good[i]]
        prev = good.copy()
        for a, b in row:
            # The lower output loses a one at 11, the upper at 01 or 10.
            okay = good[a] | (good[b] & ~(v[a] & v[b]))
            prev[a], prev[b] = v[a] & okay, v[b] & okay
        for a, b in combinations(idle, 2):
            if not v[a] & ~v[b]:
                prev[b] |= good[a]
        good = prev
    return slots


def routes(case):
    code, left, right, *masks = case
    n = 8+left+right
    require(n in (8, 10) and len(masks) == left+right and len(code) == 6*n,
            "bad central test")
    tests = domain(n, left, masks)
    pure = inputs(n)
    rows = decode(code, n)
    ans = set()
    for sign in (0, 1):
        v = [x & tests for x in pure] if sign else [tests & ~x for x in reversed(pure)]
        reflected = [tuple((n-1-b, n-1-a) for a, b in row) for row in rows]
        slots = backward(n, v, rows if sign else reflected)
        later = [0]*7
        for t in reversed(range(6)):
            later[t] = later[t+1]
            for _, hit, fail in slots[t]:
                later[t] |= hit & ~fail

        def visit(t, words, path):
            if not words:
                require(path, "empty route")
                ans.add((sign, label, path))
                return
            if words & ~later[t]:
                return
            visit(t+1, words, path)
            for i, hit, fail in slots[t]:
                if words & hit and not words & fail:
                    j = i if sign else n-1-i
                    visit(t+1, words & ~hit, path+((t, j),))

        active = reduce(int.__or__, v, 0)
        for degree in ((2, 3) if n == 8 else (3, 4)):
            for label, pattern in labels(n, left, sign, degree):
                visit(0, pattern & active, ())
    return ans


def pairs(cases):
    total = singles = 0
    out = []
    for (code, _, _), entries in cases:
        require(all(mask.bit_count() == 3 for _, mask, _ in entries),
                "a two-neighbour pulse survives")
        items = sorted({(s, mask) for s, mask, _ in entries})
        total += bool(items)
        singles += len(items)
        for (s, a), (t, b) in combinations_with_replacement(items, 2):
            out.append((code, 2-s-t, s+t, a, b))
    print("Eight-wire cores supporting a triple", total, "labels", singles,
          "pairs", len(out), flush=True)
    return sorted(out)


def pack(entries):
    # Only per-slot capacity is used. Even identical paths may be repeated.
    menu = defaultdict(set)
    for sign, label, path in entries:
        menu[sign, path].add(label)
    keys = sorted(menu)
    prices = {key: [(slot, 1 << j, 1 << slot[0]) for j, slot in enumerate(key[1])]
              for key in keys}
    used = Counter()
    maximum = count = 0
    signs = set()
    chosen = defaultdict(set)

    def rec(start, history):
        nonlocal maximum, count
        maximum = max(maximum, len(history))
        if len(history) == 6:
            count += 1
            signs.add(sum(sign for sign, _ in history))
            for key in history:
                chosen[key[0]].update(menu[key])
            return
        for i in range(start, len(keys)):
            key = keys[i]
            if any(used[x]+price > limit for x, price, limit in prices[key]):
                continue
            for x, price, _ in prices[key]:
                used[x] += price
            rec(i, history+(key,))
            for x, price, _ in prices[key]:
                used[x] -= price

    rec(0, ())
    return maximum, count, signs, chosen


def last(paired):
    hist = Counter()
    same = defaultdict(set)
    unions = {}
    groups = 0
    for base, entries in paired:
        require(all(mask.bit_count() == 4 for _, mask, _ in entries),
                "a third triple survives")
        k, count, signs, allowed = pack(entries)
        hist[k] += 1
        if k < 6:
            continue
        groups += count
        core, l, h, a, b = base
        require(l in (0, 2) and h == 2-l, "mixed pair")
        sign = h//2
        require(signs == {2 if sign else 4}, "wrong exterior counts")
        require((a | b).bit_count() == 4, "wrong union size")
        for mask in (a, b):
            C = unions.setdefault((core, sign, mask), a | b)
            require(C == a | b, "the union depends on the second mask")
        same[base].update(allowed[sign])
    print("Packing histogram", sorted(hist.items()), "groups", groups,
          "base cases", len(same), "unions", len(unions), flush=True)
    out = set()
    for (code, l, h, a, b), choices in same.items():
        for c, e in combinations_with_replacement(sorted(choices), 2):
            for first, second in ((a, b), (b, a)):
                out.add((code, 5 if l else 0, 5 if h else 0, first, second, c, e, a | b))
    return sorted(out), hist, groups
