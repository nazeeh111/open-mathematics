"""Check the certificates allowing arbitrarily many odd strips.

Run 'python3 -B expansion.py' next to positive.py and the data. No bound
on strip lengths enters this computation. The lift is proved in the paper.
"""
from collections import Counter
from functools import lru_cache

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
    assert all((fours - good).isdisjoint(s.sides[i]) for i in common)
    return overfull([s.sides[i] for i in sorted(common | rim)])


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


def conflicts(s, f, indices):
    """Exhaust reflex-end charges, two per site, necessarily consecutive."""
    rim = s.triangles[f]
    sides = [s.sides[i] for i in sorted(indices)]
    faces = set(s.triangles)
    assigned = [[] for _ in s.stars]

    def accepts(x, y):
        here = assigned[x]
        return x not in rim and (not here or (
            len(here) == 1 and frozenset((x, here[0], y)) in faces))

    def possible(todo):
        if not todo:
            return True
        for j, (x, y) in enumerate(todo):
            left, right = accepts(x, y), accepts(y, x)
            if not left and not right:
                return False
            if left != right:
                break
        else:
            # All edges allow both ends.
            j, (x, y) = 0, todo[0]
        rest = todo[:j] + todo[j+1:]
        for u, v in ((x, y), (y, x)):
            if accepts(u, v):
                assigned[u].append(v)
                ok = possible(rest)
                assigned[u].pop()
                if ok:
                    return True
        return False

    return not possible(sides)


def cover(s, f, selections, stats):
    """Prove that at least one entire selection is available."""
    avoid = set(s.axes) - s.triangles[f]
    eligible = {i for i, e in enumerate(s.sides)
                if i not in s.incident[f] and avoid.isdisjoint(e)}
    blocked = set()
    partners = [set() for _ in s.sides]
    for pair in selections:
        assert pair <= eligible
        if len(pair) == 1:
            blocked.update(pair)
        else:
            a, b = pair
            partners[a].add(b)
            partners[b].add(a)

    @lru_cache(maxsize=4096)
    def impossible(sides):
        return conflicts(s, f, sides)

    while not impossible(frozenset(blocked)):
        before = len(blocked)
        for i in sorted(eligible - blocked):
            if not partners[i] <= blocked and impossible(frozenset(blocked | partners[i])):
                blocked.add(i)
                stats["inferences"] += 1
                if impossible(frozenset(blocked)):
                    return
        assert len(blocked) > before, "Unfinished charge proof"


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
                cover(s, f, choices, stats)
    assert not strips and len(seen) == 207
    assert stats["selections"] == 2375 and stats["inferences"] == 566
    print(dict(stats))
    assert (stats["turns"], stats["direct"], stats["exceptional"]) == (30756, 10168, 84)


if __name__ == "__main__":
    check()
