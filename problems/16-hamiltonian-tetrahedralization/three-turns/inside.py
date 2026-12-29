"""Certificates for an opening inside an odd strip. Run next to expansion.py."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from expansion import admissible, direct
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
    # Columns 0,...,5 stand for 02, 13, 03, 12, H, V.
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
        h, = (t for t, row in enumerate(rows) if not row)
        assert all(len(row) in (0, 2) for row in rows)
        component = [-1]*n
        count = 0
        for root in range(n):
            if root == h or component[root] != -1:
                continue
            v, prev = root, -1
            while component[v] < 0:
                component[v] = count
                a, b = rows[v]
                prev, v = v, (b if prev == a else a)
            assert v == root
            count += 1
        assert count in (1, 2)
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
            elif p in rows[i]:
                k = 0 if q in rows[j] else 2
            else:
                k = 3 if q in rows[j] else 1
            table[r][k] |= omitted
    return table


def requests(columns):
    """At least one exterior from each group must be present."""
    l, r, d, u, h, v = columns
    return (l | r | v, h | d, h | u, l | v | h, r | v | h,
            u | r, d | l, d | r, u | l)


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
    return overfull([s.sides[k] for k in sorted(candidate)
                     if avoid.isdisjoint(s.sides[k])])


def conflicting(s, f, indices):
    """Return a subset on which charging is impossible, or the empty set.

    Literal 2i+b means charging the side i to endpoint b in the stored
    order. Toggling the last bit negates a literal. No allowed site has
    three mutually consecutive spokes, so all the bans involve at most
    two literals. A contradictory pair of paths suffices for rejection.
    """
    rim = s.triangles[f]
    faces = set(s.triangles)
    literals = [[] for _ in s.stars]
    arcs = [[] for _ in range(2*len(s.sides))]
    for i in sorted(indices):
        for b, x in enumerate(s.sides[i]):
            u = 2*i + b
            if x in rim:
                arcs[u].append(u ^ 1)
            else:
                literals[x].append((u, s.sides[i][b ^ 1]))
    for x, row in enumerate(literals):
        for (u, a), (v, b) in combinations(row, 2):
            if frozenset((x, a, b)) not in faces:
                arcs[u].append(v ^ 1)
                arcs[v].append(u ^ 1)

    def path(start):
        last = start ^ 1
        queue = [start]
        source = {start: None}
        for u in queue:
            for v in arcs[u]:
                if v == last:
                    used = {v // 2}
                    while u is not None:
                        used.add(u // 2)
                        u = source[u]
                    return used
                if v not in source:
                    source[v] = u
                    queue.append(v)
        return set()

    for i in sorted(indices):
        there = path(2*i)
        if there:
            back = path(2*i + 1)
            if back:
                return there | back
    return set()


def replace(s, e, width):
    """Substitute a ladder for one link. Preserve the rotations at its ports."""
    assert width in (3, 5)
    g = s.graph
    n = len(g)
    i, j = sorted(s.moves[e].support)
    top = [i] + list(range(n, n+2*(width-1), 2))
    bottom = [j] + list(range(n+1, n+2*(width-1), 2))
    out = [list(t) for t in g] + [[0]*3 for _ in range(2*(width-1))]
    for row, other, d in ((top, bottom, 1), (bottom, top, -1)):
        first = row[0]
        k = g[first].index(other[0])
        left, right = g[first][(k-d) % 3], g[first][(k+d) % 3]
        out[right][out[right].index(first)] = row[-1]
        for h, t in enumerate(row):
            out[t][k] = other[h]
            out[t][(k-d) % 3] = row[h-1] if h else left
            out[t][(k+d) % 3] = row[h+1] if h+1 < width else right
    return Sphere(len(out), sum(out, [])), list(zip(top, bottom, strict=True))


def protected(s, f, data, columns, fixed, stronger):
    """Verify the local restrictions for those links still allowed to expand."""
    selections = s.combinations(f, data)
    strip = set().union(*columns)
    ends = {frozenset(columns[j]) for j in (0, -1)}
    excluded = {s.moves[e].support for e in fixed}

    def expandable(i, j):
        link = frozenset((i, j))
        return (f not in link and link not in excluded and
                (strip.isdisjoint(link) or link in ends))

    trace = lru_cache(maxsize=None)(s.cycle)
    for start in range(0, len(data), 5):
        for word in data[start+2:start+5]:
            absent, unused = trace(word)
            for a, b in combinations(absent, 2):
                assert b not in s.graph[a] or not expandable(a, b)
            for e in set(data[start:start+2]):
                pair = s.moves[e].support
                assert len(pair) == 2
                if pair & absent:
                    assert len(pair & absent) == 1
                    continue
                assert e not in stronger
                for t in pair:
                    assert not any(expandable(t, h) for h in absent & set(s.graph[t]))
                    u, = pair - {t}
                    assert unused[t] != u
                    v, = set(s.graph[t]) - {u, unused[t]}
                    if expandable(t, v):
                        w, = set(s.graph[v]) - {t, unused[v]}
                        a, b, c, d = (s.triangles[j] for j in (u, t, v, w))
                        assert not (a & b & c & d)
    return selections


def dense_sets(s, f, fixed, stronger):
    """Each potentially expanded side has both opposite sites inside."""
    sets = [frozenset([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17]),
            frozenset(range(2, 18))]
    for group in sets:
        degree = Counter(x for i in group for x in s.sides[i])
        assert min(degree.values()) >= 3
        assert len(group) > 2*len(degree)-3
        sites = set(degree)
        assert sites.isdisjoint(s.triangles[f] | set(s.axes))
        for i in group - set(fixed) - stronger:
            assert all(s.triangles[t] <= sites for t in s.moves[i].support)
    return sets


def force(s, f, choices, groups, counts):
    """If no choice is wholly available, force sides to be unavailable."""
    avoid = set(s.axes) - s.triangles[f]
    eligible = {i for i, side in enumerate(s.sides)
                if i not in s.incident[f] and avoid.isdisjoint(side)}
    blocked = set()
    partners = [set() for _ in s.sides]
    for p in choices:
        assert p <= eligible
        if len(p) == 1:
            blocked.update(p)
        else:
            i, j = p
            partners[i].add(j)
            partners[j].add(i)

    @lru_cache(maxsize=4096)
    def impossible(sides):
        return any(g <= sides for g in groups) or bool(conflicting(s, f, sides))

    counts["selections"] += len(choices)
    while not impossible(frozenset(blocked)):
        before = len(blocked)
        for i in sorted(eligible - blocked):
            if not partners[i] <= blocked and impossible(frozenset(blocked | partners[i])):
                blocked.add(i)
                counts["inferences"] += 1
                if impossible(frozenset(blocked)):
                    break
        assert len(blocked) > before


def check_mark(s, f, columns, branches, counts):
    # Each listed extra link lies in the old exterior. If any one is
    # expanded, the corresponding child deals with all remaining choices.
    assert -1 in branches
    rule, *body = branches.pop(-1)
    assert rule == 2
    for e, certificate in branches.items():
        assert 0 <= e < len(s.sides)
        assert s.moves[e].support.isdisjoint(set().union(*columns))
        child, _ = replace(s, e, 3)
        method, *data = certificate
        if method == 1:
            hs = child.deletions(tuple(data))[f]
            assert direct(child, f, list(hs.values()))
            counts["child direct"] += 1
        else:
            assert method == 2
            force(child, f, admissible(child, f, data), [], counts)
            counts["child closure"] += 1

    # In the remaining case every indexed extra link is unexpanded.
    groups = []
    if branches:
        stronger = {16, 17} if len(branches) == 6 else set()
        if stronger:
            groups = dense_sets(s, f, branches, stronger)
        choices = protected(s, f, body, columns, branches, stronger)
        counts["split"] += 1
    else:
        choices = admissible(s, f, body)
        counts["closure"] += 1
    force(s, f, choices, groups, counts)


def individual(s, f, holes):
    """A single-turn candidate set can also force an angular contradiction."""
    ring = {x for x in set(s.axes) - s.triangles[f] if s.stars[x] & holes}
    avoid = set(s.axes) - s.triangles[f] - ring
    pool = {i for i, side in enumerate(s.sides)
            if i not in s.incident[f] and s.moves[i].support & holes}
    assert all(i in pool for i, side in enumerate(s.sides) if ring.intersection(side))
    return conflicting(s, f, {i for i in pool if avoid.isdisjoint(s.sides[i])})


def templates(s, e, forms, details, counts):
    for width in (3, 5):
        child, columns = replace(s, e, width)
        hs = child.deletions(forms.pop(width))
        marks = set().union(*columns) if width == 3 else set(columns[2])
        assert len(marks) == (6 if width == 3 else 2)
        for f in sorted(marks):
            for holes in hs[f].values():
                if direct(child, f, [holes]):
                    counts["individual density"] += 1
                else:
                    assert individual(child, f, holes)
                    counts["individual angles"] += 1
            if (width, f) in details:
                check_mark(child, f, columns, details.pop((width, f)), counts)
            else:
                assert direct(child, f, list(hs[f].values()))
                counts["template direct"] += 1
    assert not forms and not details


def check():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    forms, details = {}, {}
    for label, n, e, width, *pool in records("templates.txt"):
        t = forms.setdefault((label, n, e), {})
        assert width not in t
        t[width] = tuple(pool)
    for label, n, e, width, f, h, *body in records("interior.txt"):
        detail = details.setdefault((label, n, e), {}).setdefault((width, f), {})
        assert h not in detail
        detail[h] = body
    assert len(forms) == 160 and len(details) == 95
    assert set(details) <= set(forms)
    seen = set()
    counts = Counter()
    for row, old, extra in zip(records("catalogue.txt"), records("single.txt"),
                               records("exteriors.txt"), strict=True):
        label, n, *rot = row
        assert row[:2] == old[:2] == extra[:2] and row[:2] not in seen
        assert tuple(sorted(set(extra[2:]))) == extra[2:]
        counts["extra words"] += len(extra)-2
        seen.add(row[:2])
        s = Sphere(n, rot)
        pool = tuple(sorted(old[2:] + extra[2:]))
        for e, available in enumerate(exterior(s, pool)):
            key = label, n, e
            if key in forms:
                if key not in details:
                    counts["all eight direct"] += 1
                templates(s, e, forms.pop(key), details.pop(key, {}), counts)
                counts["marked links"] += 1
            else:
                assert common(s, e, available), key
                counts["uniform"] += 1
    assert not forms and not details and len(seen) == 207
    print(dict(counts))
    assert counts["uniform"] == 15218 and counts["marked links"] == 160
    assert (counts["template direct"], counts["closure"], counts["split"]) == (930, 346, 4)
    assert (counts["child direct"], counts["child closure"]) == (10, 4)
    assert (counts["individual density"], counts["individual angles"]) == (3834, 6)
    assert counts["selections"] == 14098 and counts["inferences"] == 2985
    assert counts["extra words"] == 31233 and counts["all eight direct"] == 65
    assert counts["uniform"] + counts["all eight direct"] == 15283


if __name__ == "__main__":
    check()
