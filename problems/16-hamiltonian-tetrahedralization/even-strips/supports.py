"""Check the old-cycle alternatives for a common mesh.

The old incidence tests come from the companion expansion.py. The charge
check uses direct clause search as in the independent replay-strips.py.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations

from positive import Sphere, records, overfull


def direct(s, f, rows):
    """Every possible matching is handled by the same test on the old graph."""
    rim = s.incident[f]
    fours = set(s.axes) - s.triangles[f]
    good = {x for x in fours if all(s.stars[x] & hs for hs in rows)}
    common = {i for i in range(len(s.sides)) if i not in rim and
              all(s.moves[i].support & hs for hs in rows)}
    # If any common side has been expanded, use its strip.
    # Otherwise every star in good is unchanged or has gained neighbors.
    assert all(i in common for i, side in enumerate(s.sides)
               if not good.isdisjoint(side))
    unsafe = fours - good
    usable = {i for i in common if unsafe.isdisjoint(s.sides[i])}
    return overfull([s.sides[i] for i in sorted(usable | rim)])


def admissible(s, f, data):
    """Check additional hypotheses for lifting when the matching is unknown."""
    selections = s.combinations(f, data)
    read = lru_cache(maxsize=None)(s.cycle)
    for i in range(0, len(data), 5):
        pair = set(data[i:i+2])
        for word in data[i+2:i+5]:
            missing, unused = read(word)
            assert all(missing.isdisjoint(s.graph[t]) for t in missing)
            for index in pair:
                region = s.moves[index].support
                assert len(region) == 2
                if region & missing:
                    assert len(region & missing) == 1
                    continue
                for t in region:
                    assert missing.isdisjoint(s.graph[t])
                    u, = region - {t}
                    assert unused[t] != u
                    v, = set(s.graph[t]) - {u, unused[t]}
                    if v != f:
                        w, = set(s.graph[v]) - {t, unused[v]}
                        a, b, c, d = (s.triangles[j] for j in (u, t, v, w))
                        assert not (a & b & c & d)
    return selections


def reject_charges(s, f, choices):
    """Direct search. Try to charge at least one end in every selection."""
    # A bit stands for a directed side (x,y), charged at x. Each selection
    # supplies a clause saying that one of its directed sides is charged.
    rim, faces = s.triangles[f], set(s.triangles)
    clauses = set()
    arcs = {}
    for choice in sorted(choices):
        mask = 0
        for i in choice:
            x, y = s.sides[i]
            for u, v in ((x, y), (y, x)):
                if u not in rim:
                    assert sum(u in t for t in faces) >= 5
                    mask |= 1 << arcs.setdefault((u, v), len(arcs))
        clauses.add(mask)

    # Only one direction per side. Two charges at one site must be
    # consecutive there. Even these necessary conditions are inconsistent.
    forbidden = [0]*len(arcs)
    for ((x, y), i), ((u, v), j) in combinations(arcs.items(), 2):
        if (x, y) == (v, u) or (x == u and frozenset((x, y, v)) not in faces):
            forbidden[i] |= 1 << j
            forbidden[j] |= 1 << i

    @lru_cache(None)
    def reject(todo):
        if not todo:
            return False
        pivot = min(todo, key=lambda w: (w.bit_count(), w))
        while pivot:
            bit = pivot & -pivot
            pivot ^= bit
            banned = forbidden[bit.bit_length()-1]
            remaining = frozenset(w & ~banned for w in todo if not w & bit)
            if not reject(remaining):
                return False
        # An empty clause has no branches, hence is immediately impossible.
        return True

    assert reject(frozenset(clauses))
    reject.cache_clear()


def check():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    strips = {}
    for label, n, f, *data in records("strips.txt"):
        assert (label, n, f) not in strips
        strips[label, n, f] = data
    seen = set()
    stats = Counter()
    for row, pool in zip(records("catalogue.txt"), records("single.txt"), strict=True):
        label, n, *body = row
        assert row[:2] == pool[:2] and row[:2] not in seen
        seen.add(row[:2])
        s = Sphere(n, body)
        for f, turn in enumerate(s.deletions(pool[2:])):
            for hs in turn.values():
                assert direct(s, f, [hs])
                stats["turns"] += 1
            if direct(s, f, list(turn.values())):
                stats["direct"] += 1
            else:
                choices = admissible(s, f, strips.pop((label, n, f)))
                stats["selections"] += len(choices)
                stats["exceptional"] += 1
                reject_charges(s, f, sorted(tuple(sorted(z)) for z in choices))
    assert not strips and len(seen) == 207
    assert stats["selections"] == 2375
    print(dict(stats))
    assert (stats["turns"], stats["direct"], stats["exceptional"]) == (30756, 10168, 84)


if __name__ == "__main__":
    check()
