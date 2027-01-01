"""Reconstruct all local tables by matching unused sides, then trace used links."""

from collections import defaultdict
from functools import cache
from itertools import product


def sorted_tuple(t):
    return tuple(sorted(t))


def pairs(word):
    return [word[i : i + 2] for i in range(0, len(word), 2)]


def consecutive(cycle):
    return [sorted_tuple((a, b)) for a, b in zip(cycle, cycle[1:] + cycle[:1])]


def annulus(m):
    """Two m-gons, in the notation P, S, C, B of the article."""

    def g(i):
        return 2 + i % m

    def r(i):
        return 2 + m + i % m

    pieces = {}
    for i in range(m):
        pieces["P", i] = 0, g(i), g(i + 1)
        pieces["S", i] = g(i), g(i + 1), r(i + 1)
        pieces["C", i] = g(i), r(i), r(i + 1)
        pieces["B", i] = 1, r(i), r(i + 1)
    return pieces


OPEN = (1, 11, 2, 9, 17)
DISK = tuple(t for t in annulus(8).values() if 10 not in t)
RAW = {"01", "12", "23", "34", "04", "0123", "0134", "0412", "0423", "1234"}
GAPS = (2, 3, 7)
assert len(DISK) == 27


def all_covers(faces, ports, omit=None):
    """Enumerate all covers by leaving one unused link at each visited face."""
    owners = defaultdict(list)
    for i, t in enumerate(faces):
        for e in consecutive(t):
            owners[e].append(i)
    for j, e in enumerate(ports):
        owners[e].append(-j - 1)
    graph = defaultdict(set)
    for u, v in owners.values():
        graph[u].add(v)
        graph[v].add(u)
    todo = set(range(len(faces)))
    assert all(len(graph[i]) == 3 for i in todo)
    dead = set()
    if omit is not None:
        todo -= {omit} | graph[omit]
        dead.update(sorted_tuple((omit, j)) for j in graph[omit])

    def visit(todo, dead):
        if todo:
            i = min(todo)
            for j in sorted(graph[i]):
                if j < 0 or j in todo:
                    e = sorted_tuple((i, j))
                    yield from visit(todo - {i, j}, dead | {e})
            return
        active = {
            i: [j for j in adj if sorted_tuple((i, j)) not in dead]
            for i, adj in graph.items()
            if i >= 0 and i != omit
        }
        assert all(len(neighbors) == 2 for neighbors in active.values())
        ends = {j: i for i, adj in active.items() for j in adj if j < 0}
        paths = {}
        for i in sorted(ends, reverse=True):
            if ends[i] not in active:
                continue
            a, b = i, ends[i]
            path = []
            while b >= 0:
                path.append(b)
                x, y = active.pop(b)
                a, b = b, x if y == a else y
            paths[str(-1 - i) + str(-1 - b)] = path
        if not active:
            yield "".join(sorted(paths)), paths

    return dict(visit(todo, dead))


@cache
def disk(omit=None):
    return all_covers(DISK, consecutive(OPEN), omit)


def connect(out, *routes):
    """Each input gives its contact labels and paths oriented by contact pairs."""
    adj = defaultdict(list)
    serial = 0
    for labels, matching in routes:
        for (i, j), walk in matching.items():
            a, b = labels[int(i)], labels[int(j)]
            adj[a].append((serial, b, walk))
            adj[b].append((serial, a, walk[::-1]))
            serial += 1
    if any(len(row) != (1 if k in out else 2) for k, row in adj.items()):
        return None
    used, paths = set(), {}
    for i, a in enumerate(out):
        if a not in adj or adj[a][0][0] in used:
            continue
        u, walk = a, []
        while True:
            ((k, u, step),) = [link for link in adj[u] if link[0] not in used]
            used.add(k)
            walk.extend(step)
            if u in out:
                paths[str(i) + str(out.index(u))] = walk
                break
    if len(used) == serial:
        return "".join(sorted(paths)), paths
    return None


def triangle(name):
    return {w: {w: [name]} for w in ("01", "02", "12")}


def contract(order, *pieces):
    labels, choices = zip(*pieces)
    found = {}
    for selected in product(*(p.values() for p in choices)):
        joint = connect(order, *zip(labels, selected))
        if joint is not None:
            w, steps = joint
            found.setdefault(w, steps)
    return found


def multiply(left, right):
    return contract("ABCDEF", ("ABCuvw", left), ("uvwDEF", right))


@cache
def column(j):
    return contract(
        "012345",
        ("03a", triangle(("P", j))),
        ("a4b", triangle(("S", j))),
        ("1bc", triangle(("C", j))),
        ("2c5", triangle(("B", j))),
    )


def attachment(table):
    return contract(
        "012345",
        ("1xa", triangle(("C", -1))),
        ("2xy", triangle(("B", -1))),
        ("yb5", triangle(("B", 0))),
        ("ab430", table),
    )


def strip(table, last):
    result = multiply(attachment(table), column(1))
    return result if last else multiply(result, column(2))


# Required table rows. Each entry gives the output, then the matching in
# the pentagon, its enlarged six-sided region and the remaining column(s).
ROWS = [
    ("1234", "01", "12", "35", "0324"),
    ("0315", "1234", "0314", "0415", "1325"),
    ("0425", "0134", "0325", "0324", "0415"),
    ("1324", "02", "1425", "1325", "0324"),
    ("1325", "02", "1425", "1325"),
    ("031245", "0134", "0312", "0345", "031425"),
    ("012345", "04", "0125", "23", "0345"),
    ("012534", "0412", "0124", "1534", "031425"),
    ("0512", "0134", "0312", "05"),
    ("0123", "04", "0125", "23"),
    ("1235", "01", "12", "35"),
]


@cache
def routes(word, omit=None):
    (row,) = [r for r in ROWS if r[0] == word]
    _, inside, outer, *suffix = row
    assert (inside == "02") == (omit is not None)
    table = attachment({inside: disk(omit)[inside]})
    routes = {outer: table[outer]}
    for j, wanted in enumerate(suffix, 1):
        routes = multiply(routes, {wanted: column(j)[wanted]})
    assert set(routes) == {word}
    return routes[word]


def sequence(k, mode):
    """There are n=3k+1 regions. The last is one column shorter."""
    assert k >= 1
    if mode == "initial":
        return ["012345"] * (3 * k) + ["0123"]
    if mode == "retain":
        return ["1234", "0315", "0425"] + ["1324", "0315", "0425"] * (k - 1) + ["1325"]
    assert mode == "release"
    return ["031245"] + ["012345"] * (3 * k - 2) + ["012534", "0512"]


def check():
    assert set(disk()) == RAW
    for i in GAPS:
        assert "02" in disk(i)
    assert {v for i in GAPS for v in DISK[i]} >= {0, 3, 4, 5, 12, 13}
    star = {v for t in DISK if 4 in t for v in t if v != 4}
    assert star == {0, 3, 5, 12, 13}
    assert all(4 in DISK[i] for i in GAPS)
    x, h = column(1), attachment(disk())
    a, b = strip(disk(), False), strip(disk(), True)

    def even(row):
        return {w for w in row if sum(ch in "012" for ch in w) % 2 == 0}

    assert list(map(len, (x, h, a, b))) == [13, 19, 26, 21]
    assert even(x) == {"02", "0324", "0415", "1234", "1325", "35"}
    assert even(h) == {"0245", "0314", "0315", "0325", "12", "1234", "1245"}
    assert even(a) == {
        "0134",
        "0135",
        "0234",
        "0235",
        "0315",
        "0415",
        "0425",
        "1234",
        "1235",
    }
    assert even(b) == {"01", "02", "0235", "0314", "0324", "0415", "1235", "1245"}
    for row in ROWS:
        for i in GAPS if row[1] == "02" else (None,):
            routes(row[0], i)
    print("Local tables Y, X, H, A, B", *map(len, (disk(), x, h, a, b)))
    print("Even rows", *(len(even(obj)) for obj in (x, h, a, b)))
    print(
        "All eleven constructions checked, including each of the three omission choices."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    check()
