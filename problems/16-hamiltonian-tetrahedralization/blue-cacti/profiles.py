"""Shared constants, matching products, and the enumeration of demands."""

from collections import defaultdict
from functools import cache, lru_cache
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def words(order):
    if not order:
        return {""}
    first, rest = order[0], order[1:]
    found = words(rest)
    for i, other in enumerate(rest):
        pair = "".join(sorted(first + other))
        for a, b in product(words(rest[:i]), words(rest[i + 1 :])):
            found.add("".join(sorted([pair] + pairs(a + b))))
    return found


def pairs(s):
    return [s[i : i + 2] for i in range(0, len(s), 2)]


def fuse(out, *pieces):
    """Traverse paths of singleton matchings. Closed components are forbidden."""
    adj = defaultdict(list)
    for labels, word in pieces:
        for i, j in pairs(word):
            a, b = labels[int(i)], labels[int(j)]
            adj[a].append(b)
            adj[b].append(a)
    if any(len(v) != (1 if k in out else 2) for k, v in adj.items()):
        return None
    result = ""
    for i, k in enumerate(out):
        if k not in adj:
            continue
        tail = None
        u = k
        while True:
            ns = adj.pop(u)
            t = next((x for x in ns if x != tail), None)
            if t is None:
                break
            tail, u = u, t
        result += str(i) + str(out.index(u))
    return None if adj else result


six = sorted(words("012543"))
five = sorted(words("02431") - {""})
assert (len(six), len(five)) == (51, 20)
ALL = (1 << len(six)) - 1
A = ["02", "03", "12", "13", "0123"]
TRI = ["01", "02", "12"]
WIRE = ["", "01"]
LEAF = ["23", "24", "34", "0123", "0124", "0134"]


def table(out, *pieces):
    base = six if len(out) == 6 else five
    mask = 0
    for listed in product(*(v for _, v in pieces)):
        word = fuse(out, *((s, v) for (s, _), v in zip(pieces, listed)))
        if word is not None:
            mask |= 1 << base.index(word)
    return mask


def bits(n):
    while n:
        a = n & -n
        yield a.bit_length() - 1
        n -= a


def join_mask(mask, image):
    result = 0
    for i in bits(mask):
        result |= image[i]
    return result


binary = [[table("ABCDEF", ("ABCuvw", [a]), ("uvwDEF", [b])) for b in six] for a in six]
fold = [table("ABCDE", ("ACuBDv", [w]), ("uvE", TRI)) for w in six]
bridge = [table("ABCDEF", ("ABuDEv", [w]), ("uCvF", A)) for w in six]
J = table("ABCDEF", ("ADBEX", LEAF), ("XCF", TRI))
P = table("ABCDEF", ("ADBE", A), ("CF", WIRE))
I = table("ABCDEF", ("AD", WIRE), ("BE", WIRE), ("CF", WIRE))


@cache
def indices(x):
    return tuple(bits(x))


@lru_cache(32768)
def images(y):
    return tuple(join_mask(y, row) for row in binary)


@lru_cache(32768)
def concat(x, y):
    result = 0
    image = images(y)
    for i in indices(x):
        result |= image[i]
    return result


def enc(words):
    return sum(1 << six.index(x) for x in words)


def cells(word):
    return tuple(six[i] for i in bits(word))


def mirror(v):
    def opposite(q):
        pieces = ["".join(sorted(str((int(x) + 3) % 6) for x in p)) for p in pairs(q)]
        return "".join(sorted(pieces))

    return enc(opposite(six[i]) for i in bits(v))


R = table("ABCDEF", ("ADBEX", five), ("XCF", TRI))


def bases():
    values = list(map(int, HERE.joinpath("mixedbases.txt").read_text().split()))
    n, m = values[:2]
    assert (n, m) == (286, 121) and len(values) == n + m + 2
    k, t = values[2 : 2 + n], values[2 + n :]
    for family in [k, t]:
        assert all(0 < x < ALL and x % 2 == 0 for x in family)
        assert set(family) == set(map(mirror, family))
        assert all(u & v not in (u, v) for u, v in combinations(family, 2))
    return k, t


def alphabet():
    k, t = bases()
    return (
        [("a", 1, J), ("b", 1, R)] + [("k", 2, v) for v in k] + [("t", 3, v) for v in t]
    )


def leaves(n):
    assert n >= 1
    t = J
    for _ in range(n - 1):
        t = concat(concat(t, P), J)
    return t


@cache
def inverse_tests():
    """Only single-child contexts with arbitrary flanking pure words."""
    left, right = [(0, I)], [(0, I)]
    pure = J
    for n in range(1, 6):
        for col in [I, P]:
            left.append((n, concat(pure, col)))
            right.append((n, concat(col, pure)))
        pure = concat(concat(pure, P), J)
    assert pure == concat(concat(concat(concat(J, P), J), P), J)
    tests = {c: set() for c in (2, 3, 4)}
    pending = []
    maps = []

    def put(c, m):
        if any(t & m == t for t in tests[c]):
            return
        tests[c] = {t for t in tests[c] if t & m != m}
        tests[c].add(m)
        if c == 2:
            pending.append(m)

    for (l, x), (r, y) in product(left, right):
        pre_root, pre_child = [0] * len(five), [0] * len(six)
        for i in range(1, len(six)):
            m = concat(concat(x, 1 << i), y)
            for j in bits(join_mask(m, fold)):
                pre_root[j] |= 1 << i
            for j in bits(join_mask(m, bridge)):
                pre_child[j] |= 1 << i
        for c in tests:
            if l + r + c >= 4:
                for m in pre_root:
                    put(c, m)
        maps.append((l + r, pre_child))
    for t in pending:
        if t in tests[2]:
            for w, pre in maps:
                m = join_mask(t, pre)
                for c in tests:
                    if w + c >= 3:
                        put(c, m)
    assert [len(tests[c]) for c in tests] == [199, 122, 65]
    return tests
