"""The four short sectors at a diagonal.  Search unused sides of triangles."""

from collections import defaultdict
from itertools import combinations, product
from pathlib import Path
from sys import argv, path


def shape(i, j):
    """Return the exposed triangles and the rim in cyclic order."""
    faces = []
    green = 0
    for k in range(7):
        r = f"r{k}"
        if k % 2 == 0:
            u = k // 2
            faces.append(("hxyz"[u], "xyzh"[u], r))
        if k % 2 or (k == 2 and i) or (k == 4 and j):
            g, nxt = f"g{green}", f"g{green + 1}"
            faces.extend([("p", g, nxt), (r, g, nxt)])
            green += 1
        if k < 6:
            nxt = f"r{k + 1}"
            faces.extend([(r, nxt, f"g{green}"), ("xyz"[k // 2], r, nxt)])
    faces.extend([("h", "x", "y"), ("h", "y", "z")])
    return faces, ["p", "g0", "r0", "h", "r6", f"g{green}"]


def options(faces, rim, limit):
    n = len(faces)
    sides = defaultdict(list)
    for k, f in enumerate(faces):
        for e in combinations(sorted(f), 2):
            sides[e].append(k)
    for i, contact in enumerate([0, 1, 2, 5, 4, 3]):
        sides[tuple(sorted([rim[i], rim[(i + 1) % 6]]))].append(n + contact)
    assert all(len(v) == 2 for v in sides.values())
    neighbors = [set() for _ in range(n + 6)]
    for a, b in sides.values():
        neighbors[a].add(b)
        neighbors[b].add(a)
    assert all(len(v) == (3 if i < n else 1) for i, v in enumerate(neighbors))
    alternatives = defaultdict(set)

    def record(unused, omitted):
        seen, word = set(omitted), ""
        for k in range(n, n + 6):
            if k in seen:
                continue
            v, = neighbors[k]
            if v in omitted or unused[v] == k:
                continue
            a = k
            seen.add(k)
            while v < n:
                assert v not in seen
                seen.add(v)
                w, = neighbors[v] - {a, unused[v]}
                a, v = v, w
            assert v > k
            seen.add(v)
            word += f"{k-n}{v-n}"
        if all(v in seen for v in range(n)):
            assert word
            alternatives[word].add(omitted)

    def extend(free, unused, omitted):
        if not free:
            record(unused, omitted)
            return
        # A non-omitted triangle leaves one of its sides unused.  Two
        # adjacent triangles must agree on whether to use the side.
        a = min(free)
        for b in neighbors[a]:
            if b in free or b >= n:
                extend(free - {a, b}, {**unused, a: b, b: a}, omitted)

    for count in range(limit + 1):
        for choice in combinations(range(n), count):
            omitted = frozenset(choice)
            if any(neighbors[v] & omitted for v in omitted):
                continue
            if any(len(a & omitted) > 1 for a in neighbors):
                continue
            forced = {u: v for v in omitted for u in neighbors[v] if u < n}
            extend(set(range(n)) - omitted - forced.keys(), forced, omitted)
    return alternatives


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    root = Path(__file__).resolve().parents[1]
    if len(argv) == 1:
        forest, cactus = root / "blue-forests", root / "blue-cacti"
    elif len(argv) == 3:
        forest, cactus = map(Path, argv[1:])
    else:
        raise SystemExit("Use short.py [blue-forests blue-cacti]")
    path[:0] = [str(forest), str(cactus)]
    from disks import Patch
    from tracks import SIX, pack
    from profiles import bases

    _, triangle_tables = bases()
    for i, j in product(range(2), repeat=2):
        faces, rim = shape(i, j)
        disk = Patch.__new__(Patch)
        disk.faces, disk.rim = faces, set(rim)
        disk.protected, disk.incomplete = set(), set()
        disk.prepare()
        values = options(faces, rim, 1 + i * j)
        assert set(values) <= set(SIX[1:])
        unavailable = [w for w in SIX[1:] if disk.hits(values[w])]
        assert unavailable == ["14", "13", "04", "03"][2 * i + j:2 * i + j + 1]
        good = pack(set(SIX[1:]) - set(unavailable))
        choices = sum(v & good == v for v in triangle_tables)
        assert choices
        print("Columns", i, j, "triangles", len(faces), "except", unavailable[0],
              "admissible tables", choices)


if __name__ == "__main__":
    main()
