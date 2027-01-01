"""The omission table, individual minimizers and a second realization."""

from collections import defaultdict
from itertools import combinations, product
from math import prod

from examples import free, test_hull, verify
from routes import (
    DISK,
    connect,
    contract,
    disk,
    multiply,
    routes,
    sorted_tuple,
    strip,
    triangle,
)
from surface import integer_sites, sphere

CANDIDATES = (2, 3, 7, 9, 11, 13, 14, 15, 17, 23, 25)


def omit_table(last, hole):
    children = disk(hole if hole < 27 else None)

    def part(t):
        return {"": {}} if t == hole else triangle(t)

    table = contract(
        "012345",
        ("1xa", part(27)),
        ("2xy", part(28)),
        ("yb5", part(29)),
        ("ab430", children),
    )
    for n in (30,) if last else (30, 34):
        x = contract(
            "012345",
            ("03a", part(n)),
            ("a4b", part(n + 1)),
            ("1bc", part(n + 2)),
            ("2c5", part(n + 3)),
        )
        table = multiply(table, x)
    return table


def local():
    assert tuple(i for i in range(27) if "02" in disk(i)) == CANDIDATES
    for v in (4, 6):
        link = {u for face in DISK if v in face for u in face}
        assert len(link) == 6
        assert {u for i in CANDIDATES if v in DISK[i] for u in DISK[i]} == link
    assert not any({4, 6} <= set(face) for face in DISK)
    requests = {str(i) + str(j) for i, j in combinations(range(5), 2)}
    for a, b, c, d in combinations("01234", 4):
        requests.update((a + b + c + d, a + d + b + c))
    assert len(requests) == 20
    for last in (False, True):
        request = "1325" if last else "1324"
        ok = tuple(
            i for i in range(34 if last else 38) if request in omit_table(last, i)
        )
        assert ok == CANDIDATES
        support = {
            w
            for w in requests
            if request in strip({w: {a + b: [] for a, b in zip(w[::2], w[1::2])}}, last)
        }
        assert support == {"02"}
        for i in CANDIDATES:
            assert request in strip({"02": disk(i)["02"]}, last)
    assert "0324" not in strip(disk(), False)
    print("Exact possible omissions in A and B", *CANDIDATES)


def spokes():
    """If at most two of these 27 sides are free, mark any two including them.
    Each spoke at four sites must meet this pair. Test the remaining orientations
    subject only to the pointwise angular bounds used in the proof.
    """
    adjacent = defaultdict(set)
    degree = defaultdict(int)
    for i, t in enumerate(DISK):
        for vertex in t:
            degree[vertex] += 1
        for side in combinations(sorted(t), 2):
            adjacent[side].add(i)
    covered = {
        e
        for e, pair in adjacent.items()
        if len(pair) == 2 and pair.intersection(CANDIDATES)
    }
    assert len(covered) == 27
    centers = {4, 6, 13, 14}
    assert all(degree[v] == 5 and sum(v in e for e in covered) == 5 for v in centers)
    interior = set(degree) - {1, 11, 2, 9, 17}
    allowed = [
        set(edges)
        for edges in combinations(covered, 2)
        if centers <= set().union(*edges)
    ]
    assert allowed == [{(4, 13), (6, 14)}]
    incoming = defaultdict(list)
    outgoing = defaultdict(int)

    def search(todo):
        if not todo:
            return True

        def can(u, v, e):
            if u in interior and outgoing[u] >= degree[u] - 3:
                return False
            seen = incoming[v]
            return not seen or (
                len(seen) == 1 and bool(adjacent[seen[0]] & adjacent[e])
            )

        options = [[(e, u, v) for u, v in (e, e[::-1]) if can(u, v, e)] for e in todo]
        for e, u, v in min(options, key=len):
            outgoing[u] += 1
            incoming[v].append(e)
            if search(todo - {e}):
                return True
            incoming[v].pop()
            outgoing[u] -= 1
        return False

    assert not search(covered - allowed[0])
    print("Three free sides forced by the pointwise angle bounds.")


def options(faces, modules, det):
    adj = defaultdict(list)
    for j, t in enumerate(faces[:-5]):
        for e in combinations(sorted(t), 2):
            adj[e].append(j)
    near = defaultdict(set)
    for cells in adj.values():
        if len(cells) == 2:
            a, b = cells
            near[a].add(b)
            near[b].add(a)
    lists = []
    for j in range(0, len(modules), 3):
        available = {}
        for i in CANDIDATES:
            skipped = modules[j][i]
            for donor in near[skipped]:
                if free(faces, det, donor, skipped):
                    available[sorted_tuple([donor, skipped])] = (donor, i)
        assert len(available) >= 3
        lists.append(list(available.values()))
    return lists


def count(rows):
    return sum(
        prod(len(r) for h, r in enumerate(rows) if h != i) for i in range(len(rows))
    )


def witness(faces, modules, det, chosen):
    """Choose one clean turn and all other local resets."""
    missing = {}
    requests = []
    end = len(modules)
    for j, lifts in enumerate(modules):
        h, t = divmod(j, 3)
        gap = None
        if t:
            word = "0315" if t == 1 else "0425"
        elif chosen[h] is None:
            word = "1235" if j == end - 1 else "1234"
        else:
            donor, gap = chosen[h]
            missing[donor] = lifts[gap]
            word = "1325" if j == end - 1 else "1324"
        paths = routes(word, gap)
        requests.append(
            (
                list(range(3 * j, 3 * j + 6)),
                {w: [lifts[v] for v in p] for w, p in paths.items()},
            )
        )
    requests.append(([1, 3 * end], {"01": [1, 0, 2]}))
    tag, paths = connect([2, 3 * end + 2], *requests)
    assert tag == "01"
    order = paths["01"]
    assert len(order) == len(set(order))
    assert set(order) == set(range(len(faces) - 5)) - set(missing.values())
    assert set(missing) <= set(order)
    cells = []
    for t, i in enumerate(order):
        if i not in missing:
            cells.append(sorted_tuple((0, *faces[i])))
            continue
        a, b, c, d = free(faces, det, i, missing[i])
        prev = faces[order[t - 1]] if t else faces[-5]
        if a not in prev:
            a, b = b, a
        cells.extend(
            sorted_tuple(w) for w in [(0, a, c, d), (a, b, c, d), (0, b, c, d)]
        )
    return cells, sorted(missing.items())


def test(k, near, extended):
    faces, rim, modules, _ = sphere(k)
    points = integer_sites(k, faces, rim, near)
    det, volume = test_hull(points, faces)
    if near:
        q, p, a, b = 0, 6, rim[2], rim[3]
        for z in range(len(points)):
            if z in {q, a, b, p}:
                continue
            tests = [det(q, p, a, b), det(q, p, b, z), det(q, p, z, a)]
            assert min(tests) > 0 or max(tests) < 0
        assert sum(p in t for t in faces) == 5 * (3 * k + 1) + 1
    rows = options(faces, modules, det)
    total = count(rows)
    print(k, "near" if near else "free", "counts", *map(len, rows), "meshes", total)
    samples = []
    for i in range(len(rows)):
        values = [[None] if h == i else r for h, r in enumerate(rows)]
        if k >= 3 or (k == 2 and not extended):
            values = [r[:2] for r in values]
        samples.extend(product(*values))
    found = set()
    for chosen in samples:
        cells, moves = witness(faces, modules, det, chosen)
        assert len(moves) == k
        verify(faces, det, volume, cells, moves, "retain")
        found.add(tuple(sorted(tuple(sorted(pair)) for pair in moves)))
    if k == 1 or (k == 2 and extended):
        assert len(found) == total
    print("Verified", len(found), "optimal fillings retaining D.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    import sys

    assert sys.argv[1:] in ([], ["--extended"])
    local()
    spokes()
    for k in (1, 2, 3):
        for near in (False, True):
            test(k, near, bool(sys.argv[1:]))
