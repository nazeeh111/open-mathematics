"""Verify the two extreme measurements without using the comparison code.

Enumerate every increasing function on at most three coordinates in an
ambient cube. Embed its truth vector and compare comparable pairs directly.
"""
from itertools import combinations, product
import json


def require(ok, why):
    if not ok:
        raise ValueError(why)


def patterns(n):
    columns = [sum(1 << x for x in range(1 << n) if x >> i & 1) for i in range(n)]
    full = (1 << (1 << n)) - 1
    for places in combinations(range(n), 3):
        for p in range(256):
            if any(p >> x & 1 and not p >> (x | i) & 1
                   for x in range(8) for i in (1, 2, 4)):
                continue
            word = 0
            for x in range(8):
                if not p >> x & 1:
                    continue
                cube = full
                for j, k in enumerate(places):
                    cube &= columns[k] if x >> j & 1 else full ^ columns[k]
                word |= cube
            yield word


def spectrum(n):
    rows = {}
    for w in set(patterns(n)):
        slots = frozenset(i for i in range(n) if
                          any((w >> x ^ w >> (x ^ (1 << i))) & 1 for x in range(1 << n)))
        rows[w] = slots
    comparisons = agree = failures0 = failures1 = probes = 0
    for a, b in combinations(range(n), 2):
        sigs = {}
        x, y = 1 << a, 1 << b
        for w, slots in rows.items():
            if not {a, b} <= slots:
                continue
            probes += 1
            signatures = []
            for z in (0, (1 << n)-1-x-y):
                t = tuple(w >> (z | m) & 1 for m in (0, x, y, x | y))
                left, u, v, right = t
                d = right-u-v+left
                signatures.append(d)
                if d:
                    require(t == (0, int(d < 0), int(d < 0), 1), 'binary operation')
                else:
                    require((left == u and v == right) or (left == v and u == right),
                            'two free inputs at zero difference')
            require(any(signatures), 'missing pair')
            require((signatures[0] == signatures[1]) == (len(slots) == 2), 'extra bit')
            sigs[w] = signatures
        for lo, hi in product(sigs, repeat=2):
            if lo & ~hi:
                continue
            comparisons += 1
            l, h = sigs[lo], sigs[hi]
            if l == h:
                agree += 1
                require(rows[lo] == rows[hi], 'third position not identified')
            if rows[lo] != rows[hi]:
                failures0 += int(l[0] == h[0] != 0)
                failures1 += int(l[1] == h[1] != 0)
    require(failures0 and failures1, 'one-word negative controls inactive')
    return dict(n=n, profiles=len(rows), tests=probes, ordered=comparisons,
                identical=agree, only_low=failures0, only_high=failures1)


def orientations():
    """All oriented graphs on four potential partners, including bidirected edges."""
    arcs = [(a, b) for a in range(4) for b in range(4) if a != b]
    kept = support = 0
    for i in range(1 << len(arcs)):
        edges = [e for j, e in enumerate(arcs) if i >> j & 1]
        source = {a for a, _ in edges}
        sink = {b for _, b in edges}
        common = source & sink
        words = [source - sink, source]
        for a, b in edges:
            if a in common:
                require(a not in words[0] and b not in words[0], 'lost low flip')
            if b in common:
                require(a in words[1] and b in words[1], 'lost high flip')
            exposed = any(a in w and b not in w for w in words)
            require(exposed == (a not in common or b not in common), 'crossing')
            kept += int(not exposed)
            support += 1
    return dict(graphs=1 << len(arcs), orientations=support, left_inside=kept)


if __name__ == '__main__':
    data = [spectrum(n) for n in range(3, 8)]
    require(sum(d['ordered'] for d in data) == 21795, 'wrong comparison count')
    print(json.dumps(dict(measurements=data, edges=orientations()), indent=2, sort_keys=True))
