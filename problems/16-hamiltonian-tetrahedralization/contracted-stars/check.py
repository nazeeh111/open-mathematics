"""Tests of the finite strip calculations used for the infinite family."""

from collections import Counter

from family import STEPS, Family, edge, edges, neighbors, sides

WORDS = (
    "10010100110110101101100011",
    "01001100110110101101100011",
    "11001100100110101101100011",
    (
        "0011111111001001110011011000010101101011010001010011"
        "0011011001010110010101011100001010101110101000110010"
        "0010101010101001011100010111101010000111110000011111"
    ),
    (
        "0011111111001011010001010100111110011001101010100100"
        "1110100100011101101011010001010100101110111010010000"
        "1011100000011011000101001010011011001001010111100000"
    ),
    "010100000011011",
)


def region(faces):
    """Sphere or patch checks using links, incidence and Euler's formula."""
    near, inc = neighbors(faces), edges(faces)
    assert all(len(row) in (1, 2) for row in inc.values())
    seen = {next(iter(near))}
    q = list(seen)
    for v in q:
        for u in near[v] - seen:
            q.append(u)
            seen.add(u)
    assert len(seen) == len(near)
    boundary = {e for e, t in inc.items() if len(t) == 1}
    tips = {x for e in boundary for x in e}
    for v in near:
        link = {x: set() for x in near[v]}
        for a, b, c in faces:
            if v in (a, b, c):
                x, y = sorted({a, b, c} - {v})
                link[x].add(y)
                link[y].add(x)
        seen = {next(iter(link))}
        q = list(seen)
        for x in q:
            for u in link[x] - seen:
                seen.add(u)
                q.append(u)
        assert len(q) == len(link)
        assert all(len(row) in (1, 2) for row in link.values())
        assert sum(len(row) == 1 for row in link.values()) == 2 * (v in tips)
    return boundary, len(near) - len(inc) + len(faces)


def shape(f):
    ab, cd = map(sides, f.seams)
    assert region(f.pieces[0]) == (set(ab), 1)
    assert region(f.pieces[1]) == (set(ab + cd), 0)
    assert region(f.pieces[2]) == (set(cd), 1)
    assert region(f.faces) == (set(), 2)
    assert set(neighbors(f.pieces[0])) & set(neighbors(f.pieces[1])) == set(f.seams[0])
    assert set(neighbors(f.pieces[1])) & set(neighbors(f.pieces[2])) == set(f.seams[1])
    assert not set(neighbors(f.pieces[0])) & set(neighbors(f.pieces[2]))
    near = neighbors(f.pieces[1])
    dist = {u: 0 for u in f.seams[0]}
    q = list(f.seams[0])
    for v in q:
        for w in near[v]:
            if w not in dist:
                dist[w] = 1 + dist[v]
                q.append(w)
    best = min(dist[u] for u in f.seams[1])
    assert best >= 4
    print("Distance between seams", best)


def short_cycles(faces):
    """Enumerate simple cycles of length at most six in a single or double patch."""
    inc, near = edges(faces), neighbors(faces)
    stats = Counter()

    def fill(j, rim):
        bag = [j]
        for i in bag:
            for e in sides(faces[i]):
                if e in rim:
                    continue
                if len(inc[e]) != 2:
                    return False
                for m in inc[e]:
                    if m not in bag:
                        if len(bag) == 8:
                            return False
                        bag.append(m)
        counts = Counter(e for s in bag for e in sides(faces[s]))
        if {e for e in counts if counts[e] == 1} != rim:
            return False
        num = len({x for i in bag for x in faces[i]}) - len(rim)
        if num > max(0, len(rim) - 4):
            return False
        assert len(bag) == len(rim) + 2 * num - 2
        stats[len(rim), num] += 1
        return True

    def visit(path):
        a, b = path[0], path[-1]
        if len(path) >= 3 and a in near[b] and path[1] < b:
            rim = set(sides(path))
            assert any(fill(i, rim) for i in inc[edge(a, b)]), path
        if len(path) < 6:
            for c in near[b]:
                if c > a and c not in path:
                    visit(path + [c])

    for a in near:
        visit([a])
    return stats


def strips():
    f = Family(2)
    p, b, c, q = f.pieces
    # A translated copy of the middle piece has the same numbered seams.
    lo = {u: j for j, u in enumerate(f.seams[0])}
    m = {u: f.seams[1][j] for u, j in lo.items()}
    m.update({v: v + 147 for v in neighbors(b) if v not in lo})
    assert [tuple(m[x] for x in t) for t in b] == c
    assert [m[x] for x in f.seams[1]] == f.seams[2]
    for name, patch in zip(("left", "middle", "right"), (p + b, b + c, c + q)):
        stats = short_cycles(patch)
        print(name, "cycles by length and sites inside", sorted(stats.items()))
    assert (
        min(map(len, neighbors(f.faces).values())),
        max(map(len, neighbors(f.faces).values())),
    ) == (5, 8)


def obstacle(f):
    colors = [0, 1, 2]
    assert set(f.faces[0]) == {0, 1, 2}
    near = neighbors(f.faces)
    roots = [f.faces[0]]
    for i in f.branch:
        a, b, c = f.faces[i]
        assert colors[a] != colors[b]
        while c >= len(colors):
            colors.append(None)
        colors[c] = 3 - colors[a] - colors[b]
        roots.append((a, b, c))
    for j in (0, 2):
        s = {j, 1}
        triangles = []
        for a, b, c in roots[1:]:
            if a in s and b in s:
                triangles.append((a, b, c))
                s.add(c)
        assert {edge(u, v) for u in s for v in s & near[u]} == set(edges(triangles))
    for group, rungs in f.stages:
        assert len(group) == 38 and set(group) <= set(f.branch)
        assert all(not set(f.faces[t]) & {0, 1, 2} for t in group)
        assert all(y in near[x] for x, y in rungs)
        pairs = {(colors[x], colors[y]) for x, y in rungs}
        assert len(pairs) == 9
    print("Interior triangles in disjoint groups", 38 * len(f.stages))


def optimal_stars(f):
    """An independent transversal of all but one triangle per eight columns."""
    rails = (
        "10100010100100101000101001001000100100",
        "10001001001001010001010010010100010100",
    )
    start = {5, 10}
    chosen = set(start)
    for i in range(0, len(f.stages), 2):
        pos = [0, 0]
        for j in (i, i + 1):
            group, _rungs = f.stages[j]
            rules = STEPS if j == i else [(b, a) for a, b in STEPS]
            offset = 0
            for pair in rules:
                for side, code in enumerate(pair):
                    for _ in range(2 * code - 1):
                        if rails[side][pos[side]] == "1":
                            chosen.add(f.faces[group[offset]][2])
                        offset += 1
                        pos[side] += 1
            assert offset == len(group)
            assert sum(not chosen.intersection(f.faces[t]) for t in group) == 1
        assert pos == [38, 38]
    assert all(not {a, b} <= chosen for a, b in edges(f.faces))
    assert all(not set(m).intersection(chosen) for m in f.seams)
    misses = [
        t
        for t in f.branch
        if not chosen.intersection(f.faces[t])
        and not {0, 1, 2}.intersection(f.faces[t])
    ]
    assert len(misses) == len(f.stages)
    print("Minimum uncovered inside branches", len(misses))


def paths(faces, word, rims):
    vertices = sorted(neighbors(faces))
    assert len(word) == len(vertices)
    colors = dict(zip(vertices, word))
    crossings = {}
    for i, t in enumerate(faces):
        use = [e for e in sides(t) if colors[e[0]] != colors[e[1]]]
        assert len(use) == 2
        for e in use:
            crossings.setdefault(e, []).append(i)
    endpoint = {
        e: (i, j) for i, rim in enumerate(rims) for j, e in enumerate(sides(rim))
    }
    adj = [[] for _ in faces]
    for e, t in crossings.items():
        if len(t) == 1:
            adj[t[0]].append(endpoint[e])
        else:
            x, y = t
            adj[x].append(y)
            adj[y].append(x)
    seen = set()
    matching = []
    for v, row in enumerate(adj):
        for a in row:
            if isinstance(a, int) or v in seen:
                continue
            prev, w = a, v
            while isinstance(w, int):
                assert w not in seen
                seen.add(w)
                x, y = adj[w]
                prev, w = w, (y if x == prev else x)
            matching.append(tuple(sorted((a, w))))
    assert len(seen) == len(faces)
    return sorted(matching)


def routing(f):
    left, block, right = f.pieces
    for i, w in enumerate(WORDS[:3]):
        assert w[(i + 1) % 3] == w[(i + 2) % 3] != w[i]
        assert paths(left, w, f.seams[:1]) == [((0, 1), (0, 8))]
    assert paths(right, WORDS[-1], f.seams[-1:]) == [((0, 0), (0, 2))]
    for w, exit_pair in zip(WORDS[3:5], [(1, 8), (0, 2)]):
        m = paths(block, w, f.seams)
        print("Paths through strip", m)
        assert [x for x, y in m] == [(0, 1), (0, 8)]
        assert sorted(y for x, y in m) == [(1, j) for j in exit_pair]


def main():
    if not __debug__:
        raise RuntimeError("Keep Python assertions enabled.")
    f = Family(1)
    shape(f)
    obstacle(f)
    routing(f)
    optimal_stars(Family(2))
    strips()


if __name__ == "__main__":
    main()
