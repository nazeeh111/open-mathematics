"""One marked turn, allowing both even and odd strips.

Run beside positive.py, catalogue.txt and single.txt with Python 3.10+.
Only the single-omission input pool and four displayed words are used.
"""
from collections import Counter

from positive import Sphere, records

D = {(13, 20), (19, 24), (21, 26), (27, 28)}
EXTRA = (29, 34)
SPECIAL = {(11, 50, 43, 48), (11, 50, 48, 43)}


def check_matching(s, links, f, holes, special):
    # If the matching meets 'holes', one omission is already captured.
    # Otherwise every possible matched link belongs to 'available'.
    available = [e for e in links if f not in e and holes.isdisjoint(e)]
    adequate = []
    for x, ring in enumerate(s.stars):
        if f in ring or not (ring & holes):
            continue
        if len(ring) > 4 and any(ring >= set(e) and holes.isdisjoint(e)
                                 for e in links):
            continue
        adequate.append(x)

    def branch(chosen, occupied):
        if special and D <= chosen:
            return
        options = []
        for x in adequate:
            ring = s.stars[x]
            if ring.isdisjoint(occupied):
                candidates = [e for e in available if not ring.isdisjoint(e)
                              and occupied.isdisjoint(e)]
                if not candidates:
                    return
                options.append(candidates)
        assert options, "A matching defeats the stated alternatives"
        for edge in min(options, key=len):
            branch(chosen | {edge}, occupied.union(edge))

    branch(set(), set())
    if special:
        assert adequate == [4, 8, 10, 13]
        assert D <= set(available) and len(set().union(*D)) == 8
        assert all(not s.stars[x].isdisjoint(set().union(*D)) for x in adequate)
        return {e for e in available if e in D or set().union(*D).isdisjoint(e)}


def exceptions(s, f, skip, possible):
    assert len(possible) == 25 and EXTRA in possible
    t = s.triangles
    remaining = possible - {EXTRA}
    for word in (39798586, 39798642, 56058234):
        missing, unused = s.cycle(word)
        assert unused[f] == skip and missing == {20, 26}
        # If an endpoint is omitted, an even strip takes a same-row path.
        # Otherwise separate rows or a return cost no change either.
        for i, j in list(remaining):
            if not missing.isdisjoint((i, j)) or unused[i] == j:
                remaining.remove((i, j))
                continue
            a, = set(s.graph[i]) - {j, unused[i]}
            b, = set(s.graph[j]) - {i, unused[j]}
            if t[a] & t[i] & t[j] & t[b]:
                remaining.remove((i, j))
    assert not remaining
    missing, unused = s.cycle(39526214)
    assert unused[f] == skip and missing == {21, 34}


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    counts = Counter()
    seen, exceptional = set(), set()
    for row, pool in zip(records("catalogue.txt"), records("single.txt"), strict=True):
        label, n, *rotation = row
        assert row[:2] == pool[:2] and row[:2] not in seen
        seen.add(row[:2])
        s = Sphere(n, rotation)
        links = [(i, j) for i, nbr in enumerate(s.graph) for j in nbr if i < j]
        for f, turns in enumerate(s.deletions(pool[2:])):
            for skip, holes in turns.items():
                key = (label, n, f, skip)
                possible = check_matching(s, links, f, holes, key in SPECIAL)
                if possible is None:
                    counts["ordinary"] += 1
                else:
                    exceptions(s, f, skip, possible)
                    exceptional.add(key)
                    counts["exceptional"] += 1
                    counts["even choices"] += len(possible)
    assert len(seen) == 207 and exceptional == SPECIAL
    assert counts == {"ordinary": 30754, "exceptional": 2, "even choices": 50}
    print(dict(counts))


if __name__ == "__main__":
    main()
