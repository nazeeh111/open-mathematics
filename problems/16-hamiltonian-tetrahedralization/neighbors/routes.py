"""Transfer across two adjacent five-spoke stars. Python >=3.10, assertions on.

A port label i denotes the triangle i,(i+1)%6,8. The symbol * is free.
Cells, including coned virtual triangles, are strings of four sorted digits.
No assertion about the geometry is deduced from an abstract fan.
"""

import sys
from functools import cache
from itertools import combinations, pairwise, product
from pathlib import Path

RIM = "012345"
X = "01237"
Y = "34506"
DISJOINT = ((7, 8, 9, None), (7, 5, 2, 6), (4, 11, 10, 12), (None, 0, 7, 7))
CROSS = ((7, 7, 12, 8), (8, 8, 13, 8), (7, 7, 12, 7), (8, 7, 12, 7))


def order(s):
    return "".join(sorted(s))


def cell(*items):
    t = order("".join(items))
    assert len(t) == len(set(t)) == 4
    return t


def sides(s):
    return [i + j for i, j in zip(s, s[1:] + s[:1])]


def ports(s):
    return tuple(order(i + "8") for i in sides(s))


def normalize(mesh):
    L = tuple(sorted(mesh))
    assert len(L) == len(set(L))
    return L


def cycle(x, rim):
    return tuple(cell(x, a, "8") for a in sides(rim))


BASE = normalize(set(cycle("6", X)) | set(cycle("7", Y)))


def flip(mesh, edge):
    shared = order(edge + "8")
    a, b = [t for t in mesh if set(shared) <= set(t)]
    support = set(a + b)
    assert len(support) == 5
    return normalize([t for t in mesh if t not in (a, b)] +
                     [cell(*support - {v}) for v in shared])


def drop(mesh, x, diagonal=None):
    """Remove an axis of degree 3, or switch a flat diagonal at degree 4."""
    star = [c for c in mesh if x in c and "8" in c]
    link = set("".join(star)) - set(x + "8")
    if diagonal is None:
        assert len(link) == len(star) == 3
        base = [order(link)]
    else:
        assert len(link) == len(star) == 4
        assert all(not set(diagonal) <= set(t) for t in star)
        base = [diagonal + v for v in link - set(diagonal)]
        assert len(base) == 2
    return normalize([t for t in mesh if t not in star] +
                     [cell(t, p) for t in base for p in (x, "8")])


def fan(mesh, x, rim, i):
    a = rim.index(i)
    r = rim[a+1:] + rim[:a]
    sub = cycle(x, rim)
    assert set(sub) <= set(mesh)
    return normalize([t for t in mesh if t not in sub] +
                     [cell(i, v, w, "8") for v, w in pairwise(r)])


def hexagons(i=0, j=5):
    if j <= i+1:
        yield ()
    for h in range(i+1, j):
        for A in hexagons(i, h):
            for B in hexagons(h, j):
                yield (cell(str(i), str(h), str(j), "8"),) + A + B


HEX = list(hexagons())


@cache
def graph(mesh, rim):
    adjacent = {t: tuple(w for w in mesh if len(set(t) & set(w)) == 3)
                for t in mesh}
    owners = {}
    for i, f in enumerate(ports(rim)):
        (owners[str(i)],) = [t for t in mesh if set(f) <= set(t)]
    return adjacent, owners


def pair(a, b):
    return "".join(sorted((a, b), key=lambda s: ("*" == s, s)))


def encode(L):
    return "/".join(sorted(L, key=lambda s: s.replace("*", "9")))


def maximal(mesh, rim=RIM):
    """All covers of the tree, specifying as many ports as each node allows."""
    adj, owners = graph(mesh, rim)
    edges = [(t, u) for t in mesh for u in adj[t] if t < u]
    assert len(edges) == len(mesh) - 1
    keys = []
    for used in product((False, True), repeat=len(edges)):
        deg = dict.fromkeys(mesh, 0)
        comp = {t: t for t in mesh}
        for (t, u), included in zip(edges, used):
            if included:
                deg[t] += 1
                deg[u] += 1
                assert comp[t] != comp[u]
                comp = {a: comp[t] if b == comp[u] else b for a, b in comp.items()}
        if max(deg.values()) > 2:
            continue
        choices = []
        for t in mesh:
            d = 2-deg[t]
            avail = [i for i in owners if owners[i] == t]
            choices.append(combinations(avail + ["*"] * max(0, d-len(avail)), d))
        for labels in product(*choices):
            ends = {c: [] for c in comp.values()}
            for t, L in zip(mesh, labels):
                ends[comp[t]].extend(L)
            keys.append(encode([pair(*p) for p in ends.values()]))
    assert len(keys) == len(set(keys))
    return sorted(keys)


@cache
def find(mesh, word, rim=RIM):
    """Search all disjoint passages on the prescribed cells."""
    adj, owner = graph(mesh, rim)
    requests = word.split("/")

    def start(i, left):
        if i == len(requests):
            return () if not left else None
        a, b = requests[i]

        def extend(path, remaining):
            t = path[-1]
            if b == "*" or t == owner[b]:
                ans = start(i+1, remaining)
                if ans is not None:
                    return (path,) + ans
                if b != "*":
                    return
            for u in adj[t]:
                if u in remaining:
                    ans = extend(path + (u,), remaining - {u})
                    if ans is not None:
                        return ans

        for t in (sorted(left) if a == "*" else [owner[a]]):
            if t in left:
                ans = extend((t,), left - {t})
                if ans is not None:
                    return ans

    return start(0, set(mesh))


def check(mesh, word, paths, rim):
    assert sorted(t for path in paths for t in path) == sorted(mesh)
    assert len(paths) == len(word.split("/"))
    for (a, b), path in zip(word.split("/"), paths):
        assert path
        for i, t in [(a, path[0]), (b, path[-1])]:
            assert i == "*" or set(ports(rim)[int(i)]) <= set(t)
        for t, u in pairwise(path):
            assert len(set(t) & set(u)) == 3


def basic(i, j):
    return [BASE, flip(BASE, "6"+i), flip(BASE, "7"+j),
            fan(BASE, "6", X, i), fan(BASE, "7", Y, j)]


def crossed(i, j):
    yield BASE
    yield fan(BASE, "6", X, "7")

    def choices(mesh, x, v):
        yield mesh
        one = flip(mesh, x+v)
        yield one
        yield drop(one, x)

    for t in choices(flip(BASE, "67"), "6", i):
        yield from choices(t, "7", j)


def small_cases():
    """Four-sector site beside a site of degree 4, 5 or 6."""
    x_ring = "0127"

    def pair_cone(n):
        return normalize(set(cycle("6", x_ring)) | set(cycle("7", RIM[2:n]+"06")))

    def virtual(*tris):
        return tuple(cell(t, "8") for t in tris)

    yield "Q4", virtual("013", "123"), [pair_cone(4)], RIM[:4]

    before = pair_cone(5)
    target = virtual("014", "134", "123")
    for i in "34":
        yield "Q5t"+i, target, [before, flip(before, "7"+i)], RIM[:5]
    for i in "20":
        t = fan(before, "7", "23406", i)
        yield "Q5f"+i, fan(t, "6", "012", "0"), [t], RIM[:5]
    half = drop(flip(before, "67"), "6")
    for i in "23":
        full = drop(flip(half, "7"+i), "7")
        yield "Q5d"+i, target, [before, full], RIM[:5]

    before = pair_cone(6)
    f = fan(before, "6", x_ring, "0")
    for i, target in zip("345", [6, 11, 13]):
        opts = [before, flip(before, "7"+i), f, flip(f, "7"+i)]
        yield "Q6t"+i, HEX[target], opts, RIM
    one = flip(before, "72")
    for edge in ("60", "61", "62", "67", "73"):
        yield "Q6s"+edge, HEX[6], [before, one, flip(one, edge)], RIM
    after = drop(flip(before, "67"), "6")
    assert set(after) == set(drop(before, "6", "02"))
    yield "Q6d", HEX[4], [before, flip(after, "72")], RIM


def cases():
    # Test the five-spoke fan independently with each of the two diagonals.
    old = cycle("6", "01234")
    one = flip(old, "60")
    pent = fan(old, "6", "01234", "0")
    for i in "12":
        full = drop(flip(one, "6"+i), "6")
        yield "P"+i, pent, [old, one, full], "01234"
    for a, i in enumerate(X[:4]):
        for b, j in enumerate(Y[:4]):
            k = DISJOINT[a][b]
            if k is not None:
                pool = basic(i, j) + [flip(flip(BASE, "6"+i), "7"+j)]
                yield "D"+i+j, HEX[k], pool, RIM
            yield "C"+i+j, HEX[CROSS[a][b]], list(crossed(i, j)), RIM

    # Here 63 and 73 are strict and compete for 3678.
    pool = basic("3", "3")
    L = flip(flip(BASE, "63"), "73")
    R = flip(flip(BASE, "73"), "63")
    assert set(L) - set(BASE) == {"2367", "2678", "2347", "2348", "2478"}
    assert set(R) - set(BASE) == {"3467", "4678", "2346", "2348", "2468"}
    residual = {7: {"14", "02/35"}, 0: {"15/23", "05/13", "35", "05/1*/23"},
                4: {"02", "04/23", "05/24", "05/23/4*"}}
    for k, missing in residual.items():
        assert {s for s in maximal(HEX[k]) if not any(find(t, s) for t in pool)} == missing
    yield "L", HEX[0], pool + [L, flip(L, "74")], RIM
    yield "R", HEX[4], pool + [R, flip(R, "62")], RIM
    yield "S", HEX[7], pool + [flip(L, "62"), flip(flip(BASE, "63"), "62")], RIM
    for i in "4506":
        yield "A"+i, HEX[7], pool + [drop(L, "6", "17"),
                                       flip(flip(BASE, "73"), "7"+i)], RIM

    yield from small_cases()


def certificate():
    assert len(HEX) == 14
    for k, h in enumerate(HEX):
        assert len(maximal(h)) == (19 if k in (2, 11) else 18)
    lines = []
    for name, virtual, choices, rim in cases():
        keys = maximal(virtual, rim)
        lines.append(f"{name} {' '.join(virtual)}")
        for w in keys:
            assert find(virtual, w, rim)
            for t in choices:
                ans = find(t, w, rim)
                if ans is not None:
                    check(t, w, ans, rim)
                    paths = " / ".join(" ".join(L) for L in ans)
                    lines.append(f"  {w} {choices.index(t)} {paths}")
                    break
            else:
                raise AssertionError((name, virtual, w))
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    target = Path(__file__).with_name("orders.txt")
    data = certificate()
    if sys.argv[1:] == ["--emit"]:
        target.write_text(data)
    else:
        assert not sys.argv[1:] and target.read_text() == data
    print(len(list(cases())), "cases,", data.count("\n  "), "covering path systems")
