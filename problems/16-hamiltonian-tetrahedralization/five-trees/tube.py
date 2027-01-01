"""Check all twenty requests on one integer hull by constructing its cells."""

from collections import defaultdict
from itertools import combinations, product

from check import RIM, pair, sides, tower

ring = [(-2, 1), (0, 2), (2, 1), (1, -2), (-1, -2)]
xyz = [(2 * x, 2 * y, 2) for x, y in ring]
xyz += [(4 * x, 4 * y, 0) if i != 1 else (0, 6, 1) for i, (x, y) in enumerate(ring)]
xyz += [(0, 0, -2), (0, 0, 3)]
apex = 11


def orient(i, j, k, l):
    x, y, z = xyz[i]
    (a, b, c), (d, e, f), (g, h, m) = [
        (xyz[v][0] - x, xyz[v][1] - y, xyz[v][2] - z) for v in (j, k, l)
    ]
    return a * (e * m - f * h) - b * (d * m - f * g) + c * (d * h - e * g)


def facets():
    result = set()
    for t in combinations(range(len(xyz)), 3):
        signs = [orient(*t, v) for v in range(len(xyz))]
        assert signs.count(0) < len(signs)  # Also rules out collinear triples.
        if min(signs) * max(signs) == 0:
            result.add(frozenset(i for i, s in enumerate(signs) if s == 0))
    return result


def triangulations():
    options = []
    for f in tower(1):
        if len(f) == 3:
            options.append([[f]])
        else:
            a, b, c, d = f
            options.append([[(a, b, c), (a, c, d)], [(a, b, d), (b, c, d)]])
    for choice in product(*options):
        yield [tuple(sorted([apex, *t])) for row in choice for t in row]


def routing(cells, links, bits):
    selected = defaultdict(list)
    for c, row in enumerate(links):
        links_used = [d for a, b, d in row if ((bits >> a) ^ (bits >> b)) & 1]
        if len(links_used) != 2:
            return None
        selected[c] = links_used
        for d in links_used:
            if d < 0:
                selected[d].append(c)
    cover = set()
    pairs = []
    for port in range(-1, -6, -1):
        if port not in selected or port in cover:
            continue
        cover.add(port)
        prev, here = port, selected[port][0]
        while here >= 0:
            assert here not in cover
            cover.add(here)
            a, b = selected[here]
            assert prev in (a, b)
            nxt = b if a == prev else a
            if nxt >= 0:
                assert len(set(cells[here]) & set(cells[nxt])) == 3
            prev, here = here, nxt
        assert here not in cover
        cover.add(here)
        pairs.append(pair(-1 - port, -1 - here))
    if any(i not in cover for i in range(len(cells))):
        return None
    return tuple(sorted(pairs))


def main():
    interior = tower(1)
    cap = [(a, b, apex) for a, b in sides(RIM)]
    hull = facets()
    assert hull == set(map(frozenset, interior + cap))
    assert set().union(*hull) == set(range(len(xyz)))
    for f in interior + cap:
        for a, b in sides(f):
            adjacent = [g for g in hull if {a, b} <= g]
            assert len(adjacent) == 2 and adjacent[0] & adjacent[1] == {a, b}
    demands = {((a, b),) for a, b in combinations(RIM, 2)}
    for a, b, c, d in combinations(RIM, 4):
        demands.update((((a, b), (c, d)), ((a, d), (b, c))))
    got, volumes = set(), set()
    count, sizes = 0, []
    for cells in triangulations():
        count += 1
        assert len(set(cells)) == len(cells) == 15
        dets = [abs(orient(*c)) for c in cells]
        assert min(dets) > 0
        volumes.add(sum(dets))
        owners = defaultdict(set)
        for i, c in enumerate(cells):
            for a, b in combinations(c[:3], 2):
                owners[a, b].add(i)
        for j, edge in enumerate(sides(RIM)):
            owners[pair(*edge)].add(-1 - j)
        assert all(len(row) == 2 for row in owners.values())
        links = []
        for i, c in enumerate(cells):
            row = []
            for a, b in combinations(c[:3], 2):
                (d,) = owners[a, b] - {i}
                if d < 0:
                    assert set(cap[-1 - d]) <= set(c)
                row.append((a, b, d))
            links.append(row)
        found = set()
        for bits in range(0, 1 << apex, 2):
            req = routing(cells, links, bits)
            if req:
                assert req in demands
                found.add(req)
        sizes.append(len(found))
        got.update(found)
    assert len(volumes) == 1 and count == 64 and got == demands
    assert volumes == {1832} and sorted(set(sizes)) == [10, 14, 15, 16, 17, 18, 19]
    print("Request counts by mesh:", sorted(set(sizes)))
    print(
        f"{len(hull)} facets, {count} triangulations, 15 cells each, "
        f"six times volume {volumes.pop()}, {len(got)} requests"
    )


if __name__ == "__main__":
    main()
