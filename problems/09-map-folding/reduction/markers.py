"""Verify the vertex-cover readout of the fixed uniform-seam maps.

Physical marks s_i, t_i occur at columns 32i, 32i+16. Their rows can
be chosen arbitrarily. The tested relation consists of directed order
comparisons t_i before s_j. No comparison is in the MV input.
"""

from itertools import combinations, permutations, product
from verify import check_map


def labels(n):
    word = []
    for r in range(3):
        for c in range(n):
            if c+1 < n:
                word.append(str((r+c+int(c % 16 >= 8)) % 2))
            if r < 2:
                word.append(str(r))
    return ''.join(word)


def levels(bits):
    """The vertices of the walk, including the last partial sweep."""
    marks = [z for v in bits for z in ((6, 2) if v else (4, 4))]
    marks.append(4)
    height = [marks[0], marks[0]-1]
    for p, q in zip(marks, marks[1:]):
        for h in range(p, 10):
            height.append(h)
            if h == 8:
                height.extend([7, 8]*((p-2)//2))
        height.extend([8, 9]*((q-2)//2))
        height.extend(range(8, q-2, -1))
    return height[:-1]


def sample(bits):
    n = 32*len(bits)
    h = levels(bits)
    assert len(h) == n+1
    assert all(abs(p-q) == 1 for p, q in zip(h, h[1:]))
    lanes = [max(p, q) for p, q in zip(h, h[1:])]
    cols = sorted(range(n), key=lambda i: (lanes[i], i if lanes[i]%2 == 0 else -i))
    order = [r*n+c for c in cols for r in ((2, 1, 0) if c%2 else (0, 1, 2))]
    check_map(labels(n), order)
    ranks = {x: i for i, x in enumerate(order)}
    for a, b in product(range(3), repeat=2):
        s = [ranks[a*n+32*i] for i in range(len(bits))]
        t = [ranks[b*n+32*i+16] for i in range(len(bits))]
        assert tuple(ti < si for si, ti in zip(s, t)) == bits
        for i, j in combinations(range(len(bits)), 2):
            assert (t[i] < s[j] and t[j] < s[i]) == (bits[i] or bits[j])
    return [ranks[32*i] for i in range(len(bits))], [ranks[2*n+32*i+16] for i in range(len(bits))]


def all_graphs(k):
    edges = list(combinations(range(k), 2))
    witnesses = {x: sample(x) for x in product((False, True), repeat=k)}
    if k <= 3:
        # Necessity uses only transitivity of a total order. Test against
        # even the orders that do not come from a fold.
        possible = list(permutations(range(2*k)))
    count = 0
    for mask in range(1 << len(edges)):
        graph = [e for j, e in enumerate(edges) if mask >> j & 1]

        def keep(s, t):
            return all(t[i] < s[j] and t[j] < s[i] for i, j in graph)

        covers = {x for x in witnesses if all(x[i] or x[j] for i, j in graph)}
        assert covers == {x for x, (s, t) in witnesses.items() if keep(s, t)}
        count += len(covers)
        if k <= 3:
            permitted = {tuple(p[k+i] < p[i] for i in range(k))
                         for p in possible if keep(p[:k], p[k:])}
            assert permitted == covers
    print(k, 'vertices,', 1 << len(edges), 'graphs,', count,
          'covers across the graphs, width', 32*k, flush=True)


def cube():
    """The unsmoothed OR example, with the cube bipartition grouped."""
    labels = [0, 3, 5, 6, 1, 2, 4, 7]
    edges = [(i, j) for i, j in combinations(range(8), 2)
             if (labels[i] ^ labels[j]).bit_count() == 1]
    assert len(edges) == 12 and all(i < 4 <= j for i, j in edges)
    covers = [x for x in product((0, 1), repeat=8)
              if all(x[i] or x[j] for i, j in edges)]
    assert len(covers) == 35
    for x in product((0, 1), repeat=8):
        branch = x[0] and (x[1] and (x[2] and (x[3] or all(x[4:]))))
        dnf = any(all(not bit or value for bit, value in zip(c, x)) for c in covers)
        assert (dnf or bool(branch)) == (x in covers)
    support = set(range(3, 8))
    sizes = {8, 1, len(support)}
    for i in (2, 1, 0):
        support.add(i)
        sizes.add(len(support))
    assert sizes == {1, 5, 6, 7, 8}
    print('Checked the extra disjunct on all 256 cube assignments.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('verification needs assertions enabled')
    cube()
    for k in range(1, 6):
        all_graphs(k)
    for x in product((False, True), repeat=8):
        sample(x)
    print('Checked 256 assignments at width 256 in all nine row combinations.')
