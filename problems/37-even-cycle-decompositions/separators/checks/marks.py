"""Openings with one extra contact on a subdivision of K5."""
from collections import Counter
from itertools import combinations, product
from functools import cache

PORTS = (5, 6, 7, 8)
MARKS = ((0, 1), (2, 3), (2, 4), (3, 4))
EDGES = tuple(product([0, 1], [2, 3, 4])) + tuple(
    (x, z) for z, uv in zip(PORTS, MARKS) for x in uv)
ALL = (1 << len(EDGES)) - 1


def direct(a, b):
    # Grow simple paths and use the cycle on the least remaining edge.
    neigh = [[] for _ in range(9)]
    for j, (x, y) in enumerate(EDGES):
        neigh[x].append((y, 1 << j))
        neigh[y].append((x, 1 << j))

    def paths(s, t, unused, visited):
        if s == t:
            yield 0
            return
        for w, mask in neigh[s]:
            if unused & mask and w not in visited:
                for q in paths(w, t, unused ^ mask, visited | {w}):
                    yield q | mask

    @cache
    def residue(mask):
        if mask == 0:
            return [()]
        e = mask & -mask
        i, j = EDGES[e.bit_length()-1]
        return [(q | e,) + r for q in paths(i, j, mask ^ e, {i})
                for r in residue(mask ^ e ^ q)]

    records = set()
    for x in paths(a, b, ALL, {a}):
        for y in paths(a, b, ALL ^ x, {a}):
            for r in residue(ALL ^ x ^ y):
                records.add((tuple(sorted([x, y])), tuple(sorted(r))))
    return records


def transitions(a, b):
    # Enumerate local pairings and compute the equivalence classes of edges.
    at = [[i for i, uv in enumerate(EDGES) if v in uv] for v in range(9)]
    records = set()
    for word in product((1, 2, 3), repeat=5):
        classes = list(range(len(EDGES)))
        for v, inc in enumerate(at):
            if v in (a, b):
                continue
            step = word[v] if v < 5 else 1
            for i, e in enumerate(inc):
                if (i ^ step) > i:
                    k, t = classes[e], classes[inc[i ^ step]]
                    classes = [t if j == k else j for j in classes]
        edges, cycles = [], []
        for val in set(classes):
            mask = sum(1 << j for j, c in enumerate(classes) if c == val)
            degree = [sum((mask >> j) & 1 for j in inc) for inc in at]
            if max(degree) > 2:
                break
            ends = [v for v, x in enumerate(degree) if x == 1]
            if ends == [a, b]:
                edges.append(mask)
            elif not ends and not degree[a] and not degree[b]:
                cycles.append(mask)
            else:
                break
        else:
            assert len(edges) == 2
            records.add((tuple(sorted(edges)), tuple(sorted(cycles))))
    return records


def main():
    pairs = list(combinations(PORTS, 2))
    tested = {}
    for a, b in pairs:
        choices = direct(a, b)
        assert transitions(a, b) == choices
        tested[a, b] = choices
    basis = (4, 5, 7, 9, 11, 13)
    answers = Counter()
    for v in range(64):
        sign = sum(1 << e for j, e in enumerate(basis) if v >> j & 1)
        full = set()
        for (a, b), choices in tested.items():
            best = 3
            for ps, rem in choices:
                if any((c & sign).bit_count() % 2 for c in rem):
                    continue
                m = ps[0] | ps[1]
                used = sum(bool(m & (3 << (6+2*j)))
                           for j, z in enumerate(PORTS) if z not in (a, b))
                best = min(best, used)
            assert best <= 1
            if best == 0:
                full.add((a, b))
        if sign.bit_count() % 2:
            assert any(all(z not in ab or ab in full for ab in pairs)
                       for z in PORTS)
        answers[sign.bit_count() % 2, len(full)] += 1
    print("Openings", [len(tested[ab]) for ab in pairs])
    print("Both unused contacts avoided", sorted(answers.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use normal Python assertion checking")
    main()
