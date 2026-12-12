#!/usr/bin/env python3
"""Read the displayed paths directly from arms.tex and verify all 21 routings."""
from itertools import permutations, zip_longest
from pathlib import Path
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def edge(a, b):
    return ''.join(sorted((a, b)))


def graph(key):
    vertices = [str(i) for i in range(ord(key[0]) - 63)]
    require(len(vertices) in (8, 9), "order")
    pairs = [edge(i, j) for j in vertices for i in vertices if i < j]
    bits = ''.join(format(ord(c) - 63, '06b') for c in key[1:])
    require(len(bits) - len(pairs) in range(6) and '1' not in bits[len(pairs):], "padding")
    return vertices, {e for e, bit in zip(pairs, bits) if bit == '1'}


def residue(vertices, remaining):
    if not remaining:
        return ()
    first = min(remaining)
    # Orient the first unused edge. Its even cycle has k-2 other distinct
    # vertices for some even k, which are tried in every possible order.
    for k in range(4, len(vertices) + 1, 2):
        for tail in permutations(sorted(set(vertices) - set(first)), k - 2):
            path = first + ''.join(tail) + first[0]
            edges = {edge(a, b) for a, b in zip(path, path[1:])}
            if edges <= remaining:
                rest = residue(vertices, remaining - edges)
                if rest is not None:
                    return (path,) + rest
    return None


def displayed():
    tex = Path(__file__).resolve().parents[1] / 'arms.tex'
    for row in tex.read_text(encoding="ascii").splitlines():
        if row.startswith(r'\verb|'):
            _, key, fields = row.split('|')
            row = key + fields
            require(row.endswith(r'\\'), "incomplete table row")
            yield [f.strip() for f in row[:-2].split('&')]


def selected(path):
    with Path(path).open(encoding="ascii") as inp:
        for line in inp:
            if line[0] in 'GH':
                yield line.strip()


def check(key, row):
    require(key and row and len(row) == 6 and row[0] == key, "catalogue/table mismatch")
    _, fixed, bits, *turns = row
    vertices, edges = graph(key)
    ports = [x for x in vertices if sum(x in e for e in edges) == 3]
    require(len(ports) == 6 and fixed in edges and set(fixed) <= set(ports), "terminal edge")
    require(len(bits) == 4 and set(bits) <= set('01') and bits.count('1') % 2 == 0, "signs")
    labels = dict(zip((x for x in ports if x not in fixed), map(int, bits)))
    seen = set()
    for turn in turns:
        s, t = turn.split(',')
        require(sorted([s[0], s[-1], t[0], t[-1]]) == list(labels), "endpoints")
        seen.add(frozenset((edge(s[0], s[-1]), edge(t[0], t[-1]))))
        left = edges - {fixed}
        for path in (s, t):
            require(set(path).isdisjoint(fixed) and len(path) == len(set(path)), "simplicity")
            require((len(path) - 1) % 2 == labels[path[0]] ^ labels[path[-1]], "parity")
            for a, b in zip(path, path[1:]):
                left.remove(edge(a, b))
        unused = residue(vertices, left)
        require(unused is not None, "no even-cycle partition of residue")
        print(key, fixed, bits, s, t, *unused)
    require(len(seen) == 3, "repeated pairing")
    if len(vertices) == 8 and len(set(bits)) > 1:
        images = set()
        for p in permutations(vertices):
            h = dict(zip(vertices, p))
            if {edge(h[a], h[b]) for a, b in edges} == edges:
                images.add(h[fixed[0]])
        require(images == set(ports), "terminal orbit")


if __name__ == "__main__":
    total = 0
    for data, line in zip_longest(selected(sys.argv[1]), displayed()):
        check(data, line)
        total += 3
    require(total == 21, "wrong size")
    print('checked', total)
