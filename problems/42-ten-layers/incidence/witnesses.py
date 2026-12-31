"""Witnesses for the sharp projection sizes. Network data below are one-based."""
from itertools import chain
from independent import apply


def convert(n, row, shift=0):
    out = tuple((i+shift-1, j+shift-1) for i, j in row)
    if (not all(0 <= i < j < n for i, j in out)
            or len(set(chain.from_iterable(out))) != 2*len(out)):
        raise ValueError("not an ordered matching")
    return out


def chain_word(n, k):
    return (0,)*k + (1,)*(n-k)


def swap(x, a, b):
    y = list(x)
    y[a], y[b] = y[b], y[a]
    return tuple(y)


def play(x, q):
    for row in q:
        x = apply(row, x)
    return x


def linked(h):
    """Return eighteen-wire ending and disjoint observation swaps."""
    if h == 3:
        q = [[(1, 3), (2, 4)], [(1, 2), (3, 4)], []]
        swaps = [(1, 4), (2, 3)]
    elif h == 4:
        q = [[(1, 6), (2, 5), (3, 8), (4, 7)],
             [(1, 3), (2, 4), (5, 7), (6, 8)],
             [(3, 5), (4, 6)],
             [(3, 4), (5, 6)]]
        swaps = [(1, 8), (2, 7), (3, 4), (5, 6)]
    elif h == 5:
        q = [[(1, 3), (2, 5), (4, 9), (6, 7), (8, 12), (10, 13), (11, 14), (15, 16)],
             [(3, 12), (4, 15), (5, 13), (6, 11), (7, 8), (9, 10)],
             [(3, 7), (5, 9), (8, 11), (10, 15)],
             [(7, 9), (8, 10)],
             [(7, 8), (9, 10)]]
        swaps = [(1, 8), (2, 10), (3, 12), (4, 15),
                 (5, 13), (6, 11), (7, 14), (9, 16)]
    elif h == 6:
        q0, ops = linked(5)
        return (convert(18, [(1, 4), (13, 18)]),) + q0, ops + ((0, 17),)
    else:
        raise ValueError("choose h in 3,4,5,6")
    offset = 9-len(swaps)
    return tuple(convert(18, row, offset) for row in q), convert(18, swaps, offset)


def tournament(points, low):
    """Find the minimum (or maximum) by pairing successive surviving sites."""
    sites = sorted(points)
    layers = []
    while len(sites) > 1:
        row = list(zip(sites[::2], sites[1::2]))
        layers.append(row)
        sites = [edge[0 if low else 1] for edge in row] + (sites[-1:] if len(sites)%2 else [])
    return layers


def separate(n, h):
    """A missed exchange invisible on fewer than t sites at one level."""
    k = n//2
    x = swap(chain_word(n, k), k-1, k)
    t = min(k, 1 << (h-1))
    ones = [i for i in range(n) if x[i] == 1][:t]
    zeros = [i for i in range(n) if x[i] == 0][-t:]
    a, b = tournament(ones, True), tournament(zeros, False)
    q = [u+v for u, v in zip(a, b)]
    assert len(q) < h
    q += [[] for _ in range(h-len(q))]
    assert play(x, q) == x
    for i in ones:
        for j in zeros:
            assert play(swap(x, i, j), q) == chain_word(n, k)
    return t


def audit_windows():
    n = 18
    x = swap(chain_word(n, 9), 8, 9)
    table = []
    for h in range(3, 7):
        q, ops = linked(h)
        assert len(q) == h and len(ops) == min(9, 1 << (h-2))
        assert all(j == i+1 for i, j in q[-1])
        assert len(set(chain.from_iterable(ops))) == 2*len(ops)
        assert play(x, q) == x
        checks = 0
        for a, b in ops:
            assert x[a] != x[b]
            prev = None
            for k in range(7, 12):
                w = x if k == 9 else chain_word(n, k)
                candidate = swap(w, a, b)
                if prev is not None:
                    assert all(v >= u for v, u in zip(prev, candidate))
                assert play(candidate, q) == chain_word(n, k)
                prev = candidate
                checks += 1
        table.append((h, separate(n, h), len(ops), checks))
    for n in range(2, 25):
        for h in range(1, 8):
            assert separate(n, h) == min(n//2, 1 << (h-1))
    return table


if __name__ == "__main__":
    print("Layers, separate sites, linked sites, swap checks", audit_windows())
