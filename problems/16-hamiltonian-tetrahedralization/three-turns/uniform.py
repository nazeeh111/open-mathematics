"""The uniform one-change assertions for arbitrary simultaneous odd expansions.

Run python3 -B uniform.py alongside positive.py, expansion.py and inside.py.
All input to the verifier consists of integers. A negative test here means
only that the stated sufficient condition was not used. See negative.cc and check-transitions.py for
necessity and the paper for the metric arguments.
"""
import json
from pathlib import Path
from collections import Counter
from inside import conflicting, replace
from positive import Sphere, records, one_move


def factors(s, word):
    """Read a spanning pair of cycles, including all unused incidences."""
    assert 0 < word < (1 << len(s.stars)) and word % 2 == 0
    links = [set() for _ in s.graph]
    for i, (x, y) in enumerate(s.sides):
        if ((word >> x) ^ (word >> y)) & 1:
            u, v = s.moves[i].support
            links[u].add(v)
            links[v].add(u)
    component = [-1] * len(links)
    missing = []
    count = 0
    for u, row in enumerate(links):
        assert len(row) == 2
        unused, = set(s.graph[u]) - row
        missing.append(unused)
        if component[u] >= 0:
            continue
        prev, v = -1, u
        while component[v] < 0:
            component[v] = count
            a, b = links[v]
            prev, v = v, a if prev == b else b
        assert v == u
        count += 1
    assert count == 2
    return component, missing


def candidates(s, f, table):
    """A one-omission cycle exists for every turn, using this one side."""
    return {j for j in range(len(s.sides)) if j not in s.incident[f]
            and all(s.moves[j].support & h for h in table.values())}


def star(s, f, eligible, table, x, words):
    """The four old spokes work. Check every possible new spoke."""
    assert x in set(s.axes) - s.triangles[f]
    common = candidates(s, f, table)
    assert all(i in common for i, side in enumerate(s.sides) if x in side)
    assert all(s.stars[x] & h for h in table.values())
    needed = set()
    for j in eligible:
        pair = s.moves[j].support
        if x not in s.sides[j] and s.stars[x] & pair:
            for turn, holes in table.items():
                if not pair & holes:
                    needed.add((j, turn))
    for word in words:
        component, unused = factors(s, word)
        for j, turn in needed.copy():
            a, b = s.moves[j].support
            if unused[f] == turn and component[a] != component[b]:
                needed.remove((j, turn))
    assert not needed


def eligible_links(s, f, *strips):
    """Keep links in the exterior and the precise rungs of the reduction."""
    used = set()
    allowed = set()
    for j, columns in enumerate(strips):
        for a, b in columns:
            assert a not in used and b not in used
            used.update((a, b))
        allowed.add(frozenset(columns[-1]))
        if j == 0:
            allowed.add(frozenset(columns[0]))
    return {i for i in range(len(s.sides)) if i not in s.incident[f]
            and (s.moves[i].support.isdisjoint(used) or s.moves[i].support in allowed)}


def single_tests(s, f, eligible, body, totals):
    """Direct cycles or singleton supports plus a contradiction by angles."""
    if body[0] == -1:
        assert len(body) == 4
        for u, w in zip(s.graph[f], body[1:], strict=True):
            holes, unused = s.cycle(w)
            assert not holes and unused[f] == u
        totals["no change"] += 1
        return
    assert len(body) % 4 == 0
    partners = []
    avoid = set(s.axes) - s.triangles[f]
    picked = set()
    for k in range(0, len(body), 4):
        i, *words = body[k:k+4]
        assert 0 <= i < len(s.sides) and i not in picked
        assert i not in s.incident[f] and avoid.isdisjoint(s.sides[i])
        picked.add(i)
        partners.extend([i, i, *words])
        pair = s.moves[i].support
        for w in words:
            holes, unused = s.cycle(w)
            if holes:
                assert len(holes) == 1 and holes <= pair
                continue
            # A changed pair visited in full needs both port protections.
            # No other triangle is omitted. Check the return condition.
            for b in pair:
                a, = pair - {b}
                assert unused[b] != a
                c, = set(s.graph[b]) - {a, unused[b]}
                link, = s.incident[b] & s.incident[c]
                if link in eligible:
                    d, = set(s.graph[c]) - {b, unused[c]}
                    assert not set.intersection(*(set(s.triangles[t])
                                                  for t in (a, b, c, d)))
    assert s.combinations(f, partners) == {frozenset((i,)) for i in picked}
    assert conflicting(s, f, picked)
    totals["singleton groups"] += 1
    totals["singleton choices"] += len(picked)


def index(name):
    result = {}
    for row in records(name):
        assert row[:5] not in result
        result[row[:5]] = row[5:]
    return result


def check():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    base = {row[:2]: row[2:] for row in records("catalogue.txt")}
    cycles = {row[:2]: row[2:] for row in records("single.txt")}
    slots = index("spokes.txt")
    choices = index("passages.txt")
    assert set(slots).isdisjoint(choices)
    totals = Counter()
    old = set()
    ordinary = set()
    cache = {}
    for r, n, f, *_ in records("strips.txt"):
        assert (r, n, f) not in old
        old.add((r, n, f))
        if (r, n) not in cache:
            s = Sphere(n, base[r, n])
            cache[r, n] = s, s.deletions(cycles[r, n])
        s, hs = cache[r, n]
        pool = candidates(s, f, hs[f])
        if conflicting(s, f, pool):
            totals["old angles"] += 1
        elif (r, n, -1, 1, f) in slots:
            x, *words = slots.pop((r, n, -1, 1, f))
            star(s, f, eligible_links(s, f), hs[f], x, words)
            totals["old stars"] += 1
        else:
            totals["old other"] += 1
            ordinary.add((r, n, f))
    assert len(old) == 84
    assert all(one_move(cache[r, n][0], f, list(cache[r, n][1][f].values())) is None
               for r, n, f in ordinary)
    assert (totals["old angles"], totals["old stars"], totals["old other"]) == (13, 29, 42)

    # The other program checks the basic test on the complementary templates.
    examine = {t[:5] for t in records("interior.txt") if t[5] == -1}
    assert len(examine) == 350
    remaining = set()
    seen = Counter()
    for r, n, e, width, *pool in records("templates.txt"):
        s, columns = replace(Sphere(n, base[r, n]), e, width)
        holes = s.deletions(tuple(pool))
        marks = set().union(*columns) if width == 3 else set(columns[2])
        for f in sorted(marks):
            key = r, n, e, width, f
            seen[r, n, e] += 1
            if key not in examine:
                continue
            examine.remove(key)
            eligible = eligible_links(s, f, columns)
            if conflicting(s, f, candidates(s, f, holes[f])):
                totals["template angles"] += 1
            elif key in slots:
                x, *words = slots.pop(key)
                star(s, f, eligible, holes[f], x, words)
                totals["template stars"] += 1
            elif key in choices:
                j, x, *data = choices.pop(key)
                if j == -1:
                    assert x == -1
                    single_tests(s, f, eligible, data, totals)
                else:
                    assert j in eligible and s.moves[j].support.isdisjoint(set().union(*columns))
                    star(s, f, eligible - {j}, holes[f], x, [])
                    expanded, row = replace(s, j, 3)
                    selected = eligible_links(expanded, f, columns, row)
                    single_tests(expanded, f, selected, data, totals)
                    totals["branches"] += 1
            else:
                remaining.add((r, n, e))
                totals["template other"] += 1
    assert len(seen) == 160 and set(seen.values()) == {8}
    assert not examine and not slots and not choices
    print(dict(totals))
    assert (totals["template angles"], totals["template stars"]) == (71, 39)
    assert (totals["no change"], totals["singleton groups"], totals["branches"]) == (6, 14, 4)
    assert totals["singleton choices"] == 115
    assert totals["template other"] == 220 and len(remaining) == 42
    empty = {r[:3] for r in records("empty.txt")}
    moving = {tuple(r["key"][:3]) for r in json.loads(Path("transitions.json").read_text())}
    assert (len(empty), len(moving)) == (30, 12)
    assert remaining == empty | moving
    print("Uniform guarantees at 10,210 original openings and 15,336 marked links.")
    return remaining


if __name__ == "__main__":
    check()
