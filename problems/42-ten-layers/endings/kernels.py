"""Comparator prefixes witnessing individual indispensable ending types.

An instance stores a width, a comparator list and its binary image.
The image is propagated by the two composition lemmas. The additional
checks below can regenerate it directly from the input cube.
"""
from typing import NamedTuple

from endings import act, require, width


class Prefix(NamedTuple):
    n: int
    gates: tuple
    image: frozenset


def full(n):
    return (1 << n) - 1


def literal(n, tokens):
    pairs = tuple((int(a)-1, int(b)-1) for a, b in tokens.split())
    require(all(0 <= i < j < n for i, j in pairs), 'bad local comparison')
    return Prefix(n, pairs, frozenset(act(x, pairs) for x in range(1 << n)))


def dual(a):
    n = a.n
    gates = tuple((n-1-j, n-1-i) for i, j in a.gates)

    def reverse(x):
        return sum(1 << i for i in range(n) if not x & (1 << (n-1-i)))

    return Prefix(n, gates, frozenset(map(reverse, a.image)))


def offset(gates, t):
    return tuple((i+t, j+t) for i, j in gates)


def ordinal(a, b):
    """All bits of a precede all bits of b."""
    return (frozenset(x | (full(b.n) << a.n) for x in a.image)
            | frozenset(y << a.n for y in b.image))


def disjoint(a, b):
    n = a.n + b.n
    separate = tuple((i, j) for i in range(a.n) for j in range(a.n, n))
    return Prefix(n, separate + a.gates + offset(b.gates, a.n), ordinal(a, b))


def append_free(a):
    """Add one last site and one error at the new boundary."""
    compare = tuple((i, a.n) for i in range(a.n-1))
    image = ordinal(a, literal(1, '')) | {1 << (a.n-1)}
    return Prefix(a.n+1, compare + a.gates, image)


def drop(a):
    """A prefix that collects every nonempty input into its last site."""
    k = a.n-1
    require(all(x == 0 or x & (1 << k) for x in a.image), 'failed collection')
    return Prefix(k, (), frozenset(x & full(k) for x in a.image))


def attach(a, b):
    """First perform a on the left with the first site of b as helper."""
    k = a.n-1
    n = k+b.n
    separate = tuple((i, j) for i in range(k) for j in range(k+1, n))
    return Prefix(n, separate + a.gates + offset(b.gates, k), ordinal(drop(a), b))


RIGHT = {
    '12': literal(4, '13 24 34'),
    '121': literal(5, '13 24 12 25 35 45'),
    'D': literal(5, '12 13 23 45 35'),
}
SPECIAL = {
    '121': literal(7, '12 13 23 24 56 15 36 37 23 47 45 34'),
    'D': literal(7, '12 13 23 34 35 13 67 36 57 56 25'),
}
WEAK = {
    '121': literal(4, '12 34 13'),
    'D': literal(4, '12 13 23'),
}


def core(seg):
    if seg in ('1', '2'):
        return literal(int(seg), '')
    k = width(seg)
    require(k >= 5, 'short path needs its own construction')
    p = literal(5, '12 13 24 25 35')
    if seg[0] == '2':
        p = dual(p)
    for i in range(5, k):
        p = append_free(p)
    return p


def groups(w):
    """Collect the short paths that point towards each longer component."""
    out = []
    i = 0
    while i < len(w):
        j = i
        while i < len(w) and w[i] == '12':
            i += 1
        require(i < len(w) and w[i] != '21', 'outward path of length three')
        left = i-j
        c = w[i]
        i += 1
        j = i
        while i < len(w) and w[i] == '21':
            i += 1
        right = i-j
        if c in WEAK and left+right == 0:
            out.append(c)
            continue
        if c in SPECIAL:
            if left:
                p = SPECIAL[c]
                left -= 1
            else:
                p = dual(SPECIAL[c])
                right -= 1
        else:
            p = core(c)
        for _ in range(left):
            p = attach(RIGHT['12'], p)
        for _ in range(right):
            p = dual(attach(RIGHT['12'], dual(p)))
        out.append(p)
    return out


def witness(w):
    """Concatenate groups, using a helper wire at the joins where needed."""
    if w == ('12',):
        return literal(3, '12')
    seq = groups(w)
    pivot = next((j for j, v in enumerate(seq) if isinstance(v, Prefix)), None)
    if pivot is None:
        pivot = 0
        seq[0] = WEAK[seq[0]]
    x = seq[pivot]
    for v in reversed(seq[:pivot]):
        x = attach(RIGHT[v], x)
    for v in seq[pivot+1:]:
        x = disjoint(x, v) if isinstance(v, Prefix) else dual(attach(RIGHT[v], dual(x)))
    require(x.n == sum(map(width, w)), 'wrong number of sites')
    return x
