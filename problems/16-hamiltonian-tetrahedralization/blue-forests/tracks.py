"""Matching contractions. The basic tracer is shared with deeper-layers."""

from collections import defaultdict
from functools import cache, lru_cache
from itertools import product


def family(s):
    return frozenset(s.split())


def trace(out, assignments):
    graph = defaultdict(list)
    for labels, w in assignments:
        for k in range(0, len(w), 2):
            a, b = labels[int(w[k])], labels[int(w[k + 1])]
            graph[a].append(b)
            graph[b].append(a)
    if any(len(adj) != (1 if v in out else 2) for v, adj in graph.items()):
        return None
    word = ""
    todo = set(graph)
    for x in out:
        if x not in todo:
            continue
        todo.remove(x)
        y, z = x, graph[x][0]
        while z not in out:
            todo.remove(z)
            j, k = graph[z]
            y, z = z, (j if k == y else k)
        todo.remove(z)
        word += str(out.index(x)) + str(out.index(z))
    if todo:
        return None
    return word


@cache
def binary(out, left, a, right, b):
    return trace(out, ((left, a), (right, b)))


@cache
def glue(out, *pieces):
    if len(pieces) == 1:
        return frozenset(
            t
            for w in pieces[0][1]
            if (t := trace(out, ((pieces[0][0], w),))) is not None
        )
    if len(pieces) == 2:
        (left, A), (right, B) = pieces
        return frozenset(
            t for a in A for b in B if (t := binary(out, left, a, right, b)) is not None
        )
    # Work with the first two pieces and discard any closed component.
    (left, A), (right, B) = pieces[:2]
    shared = set(left) & set(right)
    border = "".join(v for v in left + right if v not in shared)
    assert len(border) <= 10
    first = glue(border, (left, A), (right, B))
    return glue(out, (border, first), *pieces[2:])


TRI = family("01 02 12")
ONE = family("02 03 12 13 0123")
FULL = family("01 02 03 12 13 23 0123 0213")
WIRE = frozenset(("", "01"))

GAP = frozenset(("",))
X = (glue("ABCD", ("AB", WIRE), ("CD", WIRE)), ONE)
L = glue("ABCDE", ("AB", WIRE), ("CDE", TRI))


def planar(seq):
    """All partial noncrossing matchings in this cyclic order, including empty."""
    if not seq:
        yield ""
        return
    yield from planar(seq[1:])
    for j in range(1, len(seq)):
        pair = "".join(sorted((seq[0], seq[j])))
        for left, right in product(planar(seq[1:j]), planar(seq[j + 1:])):
            s = pair + left + right
            yield "".join(sorted(s[i:i + 2] for i in range(0, len(s), 2)))


W = frozenset(planar("02431")) - {""}
SIX = sorted(planar("012543"))
assert (len(SIX), len(FULL), len(W)) == (51, 8, 20)
BITS = {word: 1 << i for i, word in enumerate(SIX)}


def pack(table):
    return sum(BITS[r] for r in set(table))


def unpack(table):
    return frozenset(r for r in SIX if table & BITS[r])


def subset(a, b):
    return a & b == a


def offer(row, v):
    """Keep only inclusion-minimal lower bounds in each class."""
    if any(subset(u, v) for u in row):
        return False
    row[:] = [u for u in row if not subset(v, u)]
    row.append(v)
    return True


def minima(items):
    row = []
    for v in sorted(set(items), key=lambda v: (v.bit_count(), v)):
        offer(row, v)
    return tuple(sorted(row))


def transition(a, b):
    route = trace("ABCDEF", (("ABCuvw", a), ("uvwDEF", b)))
    return 0 if route is None else BITS[route]


ENTRIES = [[transition(a, b) for b in SIX] for a in SIX]


@cache
def indices(m):
    return tuple(i for i in range(len(SIX)) if (m >> i) & 1)


@lru_cache(65536)
def partial(i, b):
    total = 0
    row = ENTRIES[i]
    for j in indices(b):
        total |= row[j]
    return total


@lru_cache(32768)
def multiply(a, b):
    total = 0
    for i in indices(a):
        total |= partial(i, b)
    return total


def pair(first, second, top):
    """Two sectors with a wire above or below."""
    if top:
        return pack(glue("ABCDEF", ("AD", WIRE), ("BEx", first), ("CFx", second)))
    return pack(glue("ABCDEF", ("CF", WIRE), ("ADx", first), ("BEx", second)))


ID = pack(glue("ABCDEF", ("AD", WIRE), ("BE", WIRE), ("CF", WIRE)))
J = pair(TRI, TRI, True)
P = pair(TRI, TRI, False)
COLUMN = ID, P
RICH = pack(glue("ABCDEF", ("ADBEx", W), ("CFx", TRI)))
CUT = {
    "C": pair(GAP, TRI, True),
    "B": pair(TRI, GAP, True),
    "T": pair(GAP, TRI, False),
    "S": pair(TRI, GAP, False),
}
assert J == pack(glue("ABCDEF", ("ADBEx", L), ("CFx", TRI)))
assert all(multiply(ID, 1 << i) == multiply(1 << i, ID) == 1 << i
           for i in range(len(SIX)))


@cache
def close(m, omit=False):
    return glue("ABCDE", ("ACuBDv", unpack(m)), ("uvE", GAP if omit else TRI))


@cache
def bridge(m, omit=""):
    left = GAP if omit == "left" else TRI
    right = GAP if omit == "right" else TRI
    return pack(glue("ABCDEF", ("ABuDEv", unpack(m)), ("uCx", left), ("vFx", right)))


def power(a, k):
    value = ID
    for _ in range(k):
        value = multiply(value, a)
    return value


def pure(n):
    assert n >= 1
    return multiply(J, power(multiply(P, J), n - 1))


def check_basic():
    for a in (multiply(P, J), multiply(J, P)):
        assert power(a, 3) == power(a, 6)
    assert pure(3) == pure(6)
    for a, b, x in product((L, W), (L, W), X):
        if a == b == L:
            continue
        result = glue("ABCDH", ("AUCVr", a), ("UuVv", x), ("uBvDs", b), ("rsH", TRI))
        assert result == W
    for x in X:
        assert glue("ABCD", ("AULV", x), ("UBVDR", W), ("LRC", TRI)) == FULL
    print("Five-port and six-port bases, periods and red joins passed.")
