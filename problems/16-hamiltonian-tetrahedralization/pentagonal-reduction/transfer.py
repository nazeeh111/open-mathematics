"""Independent boundary tables for the quadrangle to pentagon reduction.

No third-party dependencies, numerical coordinates or precomputed route tables.
The four or five letters ABCD(E) name the outside sides in cyclic order.
"""
from functools import cache
from itertools import product


def normalize(*pairs):
    return tuple(sorted(tuple(sorted(pair)) for pair in pairs))


def planar(points):
    if not points:
        yield ()
        return
    first = points[0]
    yield from planar(points[1:])
    for k, other in enumerate(points[1:], 1):
        for a, b in product(planar(points[1:k]), planar(points[k + 1:])):
            yield normalize((first, other), *a, *b)


@cache
def requests(size):
    return frozenset(x for x in planar(tuple(range(size))) if x)


TRI = requests(3)
FOUR = requests(4)
FIVE = requests(5)


def join(out, *pieces):
    """Disjoint-set contraction, including rejection of two parallel arcs."""
    covered = set()
    ranges = [table for names, table in pieces]
    for assignment in product(*ranges):
        parent = {}
        count = {}

        def top(u):
            while u != parent[u]:
                u = parent[u]
            return u

        bad = False
        for (sides, _), match in zip(pieces, assignment):
            for i, j in match:
                x, y = sides[i], sides[j]
                for v in (x, y):
                    parent.setdefault(v, v)
                    count[v] = count.get(v, 0) + 1
                p, q = top(x), top(y)
                if p == q:
                    bad = True
                    break
                parent[p] = q
            if bad:
                break
        if bad or any(count[v] != (1 if v in out else 2) for v in count):
            continue
        ends = {}
        for j, u in enumerate(out):
            if u in count:
                ends.setdefault(top(u), []).append(j)
        assert ends and all(len(x) == 2 for x in ends.values())
        covered.add(normalize(*ends.values()))
    assert covered <= requests(len(out))
    return frozenset(covered)


def add_pair(table, i, size=5):
    """Older rim vertex i is restored, with one triangle on either side."""
    out = "ABCDE"[:size]
    new = list(out)
    new[i - 1], new[i] = "x", "y"
    return join(out, ("".join(new), table),
                (out[i - 1] + "xu", TRI), (out[i] + "yu", TRI))


def shrink(table, i, size=5):
    """Restore the first deleted triangle over rim site i."""
    out = "ABCD"[:size-1]
    order = "xy" + out[1:]
    k = (1 - i) % len(order)
    return join(out, (order[k:] + order[:k], table), ("Axy", TRI))


def show(table):
    return sorted("".join(str(i) + str(j) for i, j in t) for t in table)


def robust(table):
    if any(len(m) == 2 for m in FIVE - table):
        return False
    for x in range(5):
        partners = [k for k in range(5) if k != x]
        for a, b in zip(partners, partners[1:] + partners[:1]):
            if normalize((x, a)) not in table and normalize((x, b)) not in table:
                return False
    return True


def inverse():
    """Minimal input demands by following the triangle tests backwards."""
    ext = {(i, m): add_pair({m}, i) for i in range(5) for m in FIVE}
    end = {(i, m): shrink({m}, i) for i in range(5) for m in FIVE}
    pending = []
    saved = set()

    def insert(clause):
        if any(w <= clause for w in saved):
            return
        saved.difference_update({w for w in saved if clause <= w})
        saved.add(clause)
        pending.append(clause)

    for i, q in product(range(5), FOUR):
        insert(frozenset(m for m in FIVE if q in end[i, m]))
    assert len(saved) == 25
    for clause in pending:
        if clause in saved:
            for i in range(5):
                insert(frozenset(m for m in FIVE if ext[i, m] & clause))
    expected = {frozenset({m}) for m in FIVE if len(m) == 2}
    for x in range(5):
        p = [k for k in range(5) if k != x]
        for a, b in zip(p, p[1:] + p[:1]):
            expected.add(frozenset({normalize((x, a)), normalize((x, b))}))
    assert expected == saved and len(saved) == 30
    print("The 25 initial demands close to the 30 stated demands.")


def check():
    assert len(TRI) == 3 and len(FOUR) == 8 and len(FIVE) == 20
    assert all(add_pair(FOUR, i, 4) == FOUR for i in range(4))
    assert all(shrink(FOUR, i, 4) == TRI for i in range(4))

    # Three single sectors and one full quadrangular face at the inner site.
    # The rim has sides A through E. The high sites have indices 0 and 3.
    end = join("ABCDE", ("pAq", TRI), ("qBr", TRI), ("rCs", TRI), ("sDEp", FOUR))
    assert show(FIVE - end) == ["02", "0423", "13", "14"]
    assert all(shrink(end, i) == FOUR for i in (0, 3))

    # Two quadrangles and one triangular sector at a shared inner site.
    assert join("ABCDE", ("pABq", FOUR), ("qCr", TRI), ("rDEp", FOUR)) == FIVE

    singles = [m for m in FIVE if len(m) == 1]
    tables = []
    for bits in product(range(2), repeat=len(singles)):
        t = FIVE - {m for m, drop in zip(singles, bits) if drop}
        if robust(t):
            tables.append(t)
    lower = [t for t in tables if not any(u < t for u in tables)]
    assert len(tables) == 51 and len(lower) == 15 and {len(t) for t in lower} == {17}
    for i in (0, 3):
        assert robust(add_pair(end, i))
        print("First extension at", i, "can miss", show(FIVE - add_pair(end, i)))
    for table, i in product(lower, range(5)):
        assert robust(add_pair(table, i))
        assert shrink(table, i) == FOUR
    print("All 75 subsequent extensions and 75 final triangle attachments passed.")
    inverse()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run these checks with Python assertions enabled")
    check()
