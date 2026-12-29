"""Verify the uniform exterior test for an even marked strip.

Run alongside positive.py and the two cycle lists. The remaining marked links
are identified by short.txt and checked independently by row_templates.cc.
"""
from positive import Sphere, overfull, records


def indices(s):
    """For a link i<j, give the two left neighbors at ports 0 and 2."""
    links = []
    for i, row in enumerate(s.graph):
        for j in row:
            if i < j:
                p = row[(row.index(j)-1) % 3]
                other = s.graph[j]
                q = other[(other.index(i)+1) % 3]
                assert len(s.triangles[i] & s.triangles[j] &
                           s.triangles[p] & s.triangles[q]) == 1
                assert s.moves[len(links)].support == {i, j}
                links.append((i, j, p, q))
    return links


def exterior(s, pool):
    """Trace the cycles and record which omission supplies which exterior."""
    n = len(s.graph)
    links = indices(s)
    # The six columns represent 02, 13, 01, 23, H and V in that order.
    table = [[0]*6 for _ in links]
    assert tuple(sorted(set(pool))) == pool
    for w in pool:
        assert 0 < w < 1 << len(s.stars) and w % 2 == 0
        color = [(w >> x) & 1 for x in range(len(s.stars))]
        rows = [[] for _ in range(n)]
        for (i, j, p, q), (x, y) in zip(links, s.sides, strict=True):
            if color[x] != color[y]:
                rows[i].append(j)
                rows[j].append(i)
        missing = {t for t, row in enumerate(rows) if not row}
        assert len(missing) in (1, 2)
        assert all(len(row) in (0, 2) for row in rows)
        component = [-1]*n
        count = 0
        for root in range(n):
            if root in missing or component[root] != -1:
                continue
            v, prev = root, -1
            while component[v] < 0:
                component[v] = count
                a, b = rows[v]
                prev, v = v, (b if prev == a else a)
            assert v == root
            count += 1
        assert count in (1, 2)
        if len(missing) == 2:
            # Omitting j gives an upper-row visit at i, and conversely.
            assert count == 1
            for r, (i, j, p, q) in enumerate(links):
                if len({i, j} & missing) == 1:
                    z, = missing - {i, j}
                    k = 2 if j in missing else 3
                    table[r][k] |= 1 << z
            continue
        h, = missing
        omitted = 1 << h
        for r, (i, j, p, q) in enumerate(links):
            if h == i or h == j:
                continue
            if count == 2:
                if component[i] == component[j]:
                    continue
                k = 4
            elif j not in rows[i]:
                k = 5
            elif (p in rows[i]) == (q in rows[j]):
                k = 0 if q in rows[j] else 1
            else:
                continue
            table[r][k] |= omitted
    return table


def requests(columns):
    """At least one exterior from each group must be present."""
    l, r, a, b, h, v = columns
    return (l | v, r | v, h | a, h | b, b | r, a | l, a | r, b | l)


def common(s, e, columns):
    """A sufficient condition simultaneously for either row and every column."""
    turns = requests(columns)
    if not all(turns):
        return False
    i, j = s.moves[e].support
    poles = s.triangles[i] ^ s.triangles[j]
    corners = s.triangles[i] | s.triangles[j]
    candidate = set()
    for k in range(len(s.sides)):
        a, b = s.moves[k].support
        pair = (1 << a) | (1 << b)
        if a not in (i, j) and b not in (i, j) and all(pair & t for t in turns):
            candidate.add(k)
    # The poles gain neighbors in the marked strip. At other four-valent
    # sites keep only intact exterior stars with every spoke a candidate.
    avoid = set(s.axes) - poles
    for x in set(s.axes) - corners:
        if all(k in candidate for k, side in enumerate(s.sides) if x in side):
            avoid.remove(x)
    wanted = {k for k in candidate if avoid.isdisjoint(s.sides[k])}
    return overfull([s.sides[k] for k in sorted(wanted)])


def check():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    names = set()
    for row in records("short.txt"):
        key = row[:4]
        assert len(row) >= 8 and key not in names
        names.add(key)
    original = set()
    uniform = short = word_count = 0
    for seed, old, more in zip(records("catalogue.txt"), records("single.txt"),
                               records("ends.txt"), strict=True):
        label, n, *body = seed
        assert seed[:2] == old[:2] == more[:2] and seed[:2] not in original
        original.add(seed[:2])
        s = Sphere(n, body)
        assert tuple(sorted(set(more[2:]))) == more[2:]
        word_count += len(more)-2
        pool = tuple(sorted(old[2:]+more[2:]))
        for e, options in enumerate(exterior(s, pool)):
            if (label, n, e, 2) in names:
                names.remove((label, n, e, 2))
                names.remove((label, n, e, 4))
                short += 1
            else:
                assert common(s, e, options), (label, n, e)
                uniform += 1
    assert not names and len(original) == 207
    assert (uniform, short, word_count) == (12595, 2783, 123523)
    print("direct links", uniform, "links for short templates", short,
          "additional words", word_count)


if __name__ == "__main__":
    check()
