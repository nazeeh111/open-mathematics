"""Five-contact calculations for the layer lemma and the comparison family.

No mesh or path is supplied by this table. Paths in examples are checked
separately in reproduce.py. The vertex sets used below are abstract.
"""
from functools import lru_cache
from itertools import product

if not __debug__:
    raise SystemExit("Run without Python optimization")

ALPHABET = "LR LRUV LU LURV LURX LUVX LV LVRX LX LXRU LXRV LXUV RU RV RVUX RX RXUV UV UX VX".split()
SUBSETS = [
    "11000000100100011000",
    "00101011011111001000",
    "11011011010111110010",
    "11110111111010001001",
    "11111111011110111011",
    "11110101011101111110",
    "11111101110101101101",
    "11111101111110110111",
    "11011111111111101011",
    "11011111111001111111",
]
INDEX = [
    "1205081006",
    "3040000000",
    "6071000700",
    "0819000100",
    "0000000000",
    "1000000000",
    "4000000000",
    "5000000000",
    "0000000000",
    "0019000100",
]
LEAF = frozenset("LR LX RX LRUV LXUV RXUV".split())
COL = frozenset("LU LV RU RV LRUV".split())
ROOT = frozenset("AX BX AB".split())


def rename(state, inside, outside):
    return state.translate(str.maketrans(inside, outside))


def trace(paths, ports):
    """Return the exposed pairs and number of circuits, or None on mismatch."""
    adj = {}
    for packet in paths:
        for u, v in zip(packet[::2], packet[1::2]):
            adj.setdefault(u, []).append(v)
            adj.setdefault(v, []).append(u)
    if any(len(a) != (1 if x in ports else 2) for x, a in adj.items()):
        return None
    pairs = []
    cycles = 0
    while adj:
        todo = [min(adj)]
        tips = []
        while todo:
            u = todo.pop()
            if u not in adj:
                continue
            todo.extend(adj.pop(u))
            if u in ports:
                tips.append(u)
        if tips:
            assert len(tips) == 2
            pairs.append("".join(sorted(tips)))
        else:
            cycles += 1
    return "".join(sorted(pairs)), cycles


def two_columns():
    result = set()
    for a, b in product(COL, COL):
        output = trace((rename(a, "RV", "ij"), rename(b, "LU", "ij")), "LRUV")
        if output and not output[1]:
            result.add(output[0])
    return frozenset(result)


DOUBLE = two_columns()


@lru_cache(maxsize=None)
def combine_pair(a, b, gap):
    states = set()
    for k, r in product(gap, ROOT):
        output = trace((rename(a, "XRV", "Aij"),
                        rename(k, "LURV", "ijpq"),
                        rename(b, "XLU", "Bpq"), r), "LRUVX")
        if output and not output[1]:
            states.add(output[0])
    return frozenset(states)


def combine(A, B, gap=COL):
    return frozenset().union(*(combine_pair(a, b, gap) for a, b in product(A, B)))


def closes(block, left_column, last_leaf, right_column):
    output = trace((block, rename(left_column, "LURV", "RVij"),
                    rename(last_leaf, "LURV", "ijpq"),
                    rename(right_column, "LURV", "pqLU")), "")
    return output == ("", 1)


def test_layers():
    keys = [frozenset(x for x, b in zip(ALPHABET, mask) if b == "1")
            for mask in SUBSETS]
    assert keys[0] == LEAF and all(len(mask) == 20 for mask in SUBSETS)
    assert all(({"LXUV", "RXUV"} & subset) for subset in keys)
    for i, row in enumerate(INDEX):
        assert len(row) == 10
        for j, symbol in enumerate(row):
            result = combine(keys[i], keys[j])
            assert keys[int(symbol)] <= result <= set(ALPHABET)
    assert closes("LXUV", "RU", "LX", "RV")
    assert closes("RXUV", "LU", "RX", "LV")
    print("Two layers: 100 combinations and both closures agree.")


# Ordered binary trees supplied by Hamiltonian cycles across one triangular
# annulus and vertex tetrahedralizations, Lemma on the empty block.
# An internal node (left, gap, right) has one or two ladder columns.
def node(a, b, width=1):
    return (a, width, b)


def obstruction():
    a = None
    t = node(a, a, 2)
    u = node(t, t)
    s = node(a, node(a, u))
    p = node(node(node(s, s), a), a)
    q = node(node(u, a), a)
    v = node(a, node(t, a), 2)
    m = node(v, v)
    j = node(p, node(node(q, q), node(a, a)))
    return node(m, j)


def summarize(tree):
    if tree is None:
        return 1, 0, LEAF
    left, h, right = tree
    a, b, A = summarize(left)
    c, d, B = summarize(right)
    return a+c, b+d+h, combine(A, B, (COL if h == 1 else DOUBLE))


def test_obstruction():
    assert DOUBLE == set("LR LRUV LU LURV RV UV".split())
    tree = obstruction()
    assert summarize(tree) == (36, 47, frozenset())
    assert [len(summarize(branch)[2]) for branch in tree[::2]] == [16, 5]
    print("Comparison block: 36 leaves, 47 columns, empty state set.")


if __name__ == "__main__":
    test_layers()
    test_obstruction()
