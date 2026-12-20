"""Small independent replay by following paired edge incidences."""
from itertools import combinations, product


def partitions(edges):
    incident = {}
    for i, edge in enumerate(edges):
        for u in edge:
            incident.setdefault(u, []).append(i)

    def choices(items):
        a = items[0]
        for b in items[1:]:
            rest = [i for i in items if i != a and i != b]
            yield [(a,b)]+([tuple(rest)] if rest else [])

    for turn in product(*(choices(s) for s in incident.values())):
        paired = {}
        for v, matching in zip(incident, turn):
            for a,b in matching:
                paired[v,a] = b
                paired[v,b] = a
        left = set(range(len(edges)))
        blocks = []
        while left:
            e = first = min(left)
            start = edges[e][0]
            v = start
            seen = set()
            block = 0
            while v not in seen:
                seen.add(v)
                a,b = edges[e]
                left.remove(e)
                block |= 1 << e
                v = a if b == v else b
                e = paired[v,e]
            if v != start or e != first:
                break
            blocks.append(block)
        else:
            yield blocks


def odd(weights, parts):
    return any((b & weights).bit_count() % 2 for b in parts)


def test():
    k = list(combinations(range(5),2))
    assert all(odd(1023, p) for p in partitions(k))
    h = list(combinations(range(4),2))+[(0,1),(2,3)]
    parts = list(partitions(h))
    for w in range(256):
        if w.bit_count()%2 == 0:
            assert any(not odd(w, p) for p in parts)
    assert sum(not odd(65, p) for p in parts) == 3
    for p in parts:
        if not odd(65, p):
            assert any(b.bit_count() == 2 for b in p)
    for i,j in product(range(1,4), repeat=2):
        direct = [(2,6),(3,7),(0,8),(1,8),(8,4),(8,5)]
        for base, offset in [(0,i),(4,j)]:
            direct += [(base,base+offset),
                       tuple(base+t for t in range(1,4) if t != offset)]
        assert all(odd(1023, p) for p in partitions(direct))
    print("Independent incidence replay passed on K5, all 128 weights and nine routings")


if __name__ == "__main__":
    test()
