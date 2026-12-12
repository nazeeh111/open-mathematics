"""Exact checks on the prime basins, an increasing-quotient family and a sparse family."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
old = run_path(str(HERE/'dense-cuts.py'))
other = run_path(str(HERE/'near-maximum.py'))
prime = run_path(str(HERE/'basin-lengths.py'))['prime']


def edge(g, i, j):
    return (g[i] >> j) & 1


def opposite(g):
    return tuple(((1 << len(g))-1) ^ row ^ (1 << i) for i, row in enumerate(g))


def record_counts(g, sizes, total):
    # Work in the supplied orientation. On reversal the two sides of a
    # visit exchange places but the number of exterior runs is unchanged.
    # H = the three roots and the first block. J = the first block.
    # A cycle visiting J has a free step in the reversed tournament.
    blocks = []
    at = 3
    out = Counter()
    for b, size in enumerate(sizes):
        block = tuple(range(at, at+size))
        assert all(edge(g, i, j) for i in range(3, at) for j in block)
        paths = Counter()
        for k in range(1, size+1):
            for w in permutations(block, k):
                if all(edge(g, i, j) for i, j in zip(w, w[1:])):
                    paths[sum(1 << i for i in w), w[0], w[-1]] += 1
                    if k >= 3 and w[0] == min(w) and edge(g, w[-1], w[0]):
                        # A cycle missing all roots stays in a single block.
                        out[b == 0, 0] += 1
        blocks.append(paths)
        at += size
    assert at == len(g)

    for r in (1, 2, 3):
        for roots in combinations(range(3), r):
            for tail in permutations(roots[1:]):
                order = (roots[0], *tail)
                gaps = tuple(zip(order, order[1:]+order[:1]))
                states = Counter({((0,)*r, False): 1})
                for b, paths in enumerate(blocks):
                    # Choose disjoint paths, with either end identified only
                    # by its relation to the adjacent root. Keep the mask
                    # until every gap has been handled in this block.
                    pack = Counter({(0, ()): 1})
                    for a, c in gaps:
                        choices = Counter({(0, 0): 1})
                        for (mask, first, last), count in paths.items():
                            tag = 1+edge(g, last, c)+2*edge(g, a, first)
                            choices[mask, tag] += count
                        new = Counter()
                        for (used, tags), x in pack.items():
                            for (mask, t), y in choices.items():
                                if used & mask == 0:
                                    new[used | mask, tags+(t,)] += x*y
                        pack = new
                    types = Counter()
                    for (_, t), x in pack.items():
                        types[t] += x
                    new = Counter()
                    for (state, live), x in states.items():
                        for tags, y in types.items():
                            if any(t and t <= 2 and s == 0 for s, t in zip(state, tags)):
                                continue  # this would require a missing step from a root
                            # States are 0 for empty, 1 or 2 for H only,
                            # 3 or 4 after entering the exterior. Even means
                            # the last vertex beats the next root.
                            upd = tuple(s if t == 0 else 1+(t-1) % 2+2*int(b > 0)
                                        for s, t in zip(state, tags))
                            new[upd, live or (b == 0 and any(tags))] += x*y
                    states = new
                for (state, live), ways in states.items():
                    if all(s in (2, 4) or (s == 0 and edge(g, u, v))
                           for s, (u, v) in zip(state, gaps)):
                        # A directed cyclic order in a tournament always
                        # has at least three vertices.
                        out[live, state.count(4)] += ways
    assert sum(out.values()) == total
    return [out[True, k] for k in range(4)]


def profile(g, h, changes):
    n = len(g)
    H, E = set(range(h)), set(range(h, n))
    degree = [sum(edge(g, i, j) for j in H) for i in range(h)]
    mu = F(h-1, 2)
    seq = sorted(degree)
    density = min(F(sum(seq[:i])-i*(i-1)//2, i*(h-i)) for i in range(1, h))
    assert density > 0
    q = sum(edge(g, i, j) for i in H for j in E)
    X = {z for z in E if sum(edge(g, z, i) for i in H) < F(3*h, 5)}
    B = {i for i in H if sum(edge(g, i, j) for j in E) >= h-1-degree[i]-density*h/4}
    D = sum(max(mu-degree[i], 0) for i in B)
    A = {i for i in H-B if abs(degree[i]-mu) <= F(h, 16)}
    print('h', h, 'density', density, 'q', q, 'B', sorted(B), 'D_B', D, 'm', len(X),
          'product/h', (1+F(q, h))*(1+len(X)+F(D, h))/h)
    if changes is not None:
        def drift(U, V):
            return sum(d for (i, j), d in changes.items() if i in U and j in V)
        print('boundary sum', drift(H, E), 'ordinary-to-exceptional sum', drift(H-B, B))
        scores = {i: F(sum(edge(g, i, j)-edge(g, j, i) for j in A), len(A)) for i in A}
        if len(A) < 2:
            print('circulation support', sorted(A), 'no tested arcs')
        else:
            weights = {(i, j): 1-scores[i]+scores[j] for i in A for j in A if edge(g, i, j)}
            assert all(sum(w for (i, j), w in weights.items() if i == v)
                       == sum(w for (i, j), w in weights.items() if j == v) for v in A)
            print('circulation support', sorted(A), 'least weight', min(weights.values()),
                  'weighted sum', sum(changes[e]*w for e, w in weights.items()))
    return H, E, B, X


def basins():
    for g, total, changes in old['basins']():
        n = len(g)
        h, sizes = (6, [3]*5) if n == 18 else (9, [6]+[3]*4+[6])
        rev = opposite(g)
        assert prime(rev)
        print('basin', n, 'converse, total', total)
        H, E, B, X = profile(rev, h, {(j, i): d for (i, j), d in changes.items()})
        assert not X and B == set(range(3))
        assert all(not edge(rev, i, z) for i in H-B for z in E)
        # All starts are in the three roots. Exhibit three valid excursions.
        zz = next(z for z in permutations(sorted(E), 3)
                  if all(edge(rev, i, z[i]) and edge(rev, z[i], i+3) for i in range(3)))
        print('excursions', [(i, zz[i], i+3) for i in range(3)], 'r = 3')
        counts = record_counts(g, sizes, total)
        print('free-step cycles by k=0,1,2,3', *counts)
        print('first moment', F(sum(k*x for k, x in enumerate(counts)), sum(counts)),
              'second moment', F(sum(k*k*x for k, x in enumerate(counts)), sum(counts)))
        goal = 4 if n == 18 else 7
        print('root change', changes[0, 1], 'selected change', changes[0, goal])


def example(h, length, s):
    """Two regular carousels with a transitive middle part, as in the paper."""
    p = h//2
    assert h == 2*p+1 and 1 <= s <= p and length >= 1
    rows = [0]*(2*h+length)
    S, L = set(range(s)), set(range(p, h-1))
    assert not S & L

    def arc(i, j):
        assert i != j and not edge(rows, i, j) and not edge(rows, j, i)
        rows[i] |= 1 << j

    for base in (0, h):
        for i in range(h):
            for a in range(1, p+1):
                arc(base+i, base+(i+a) % h)
    for i in range(h):
        for j in range(h):
            if i == j or (i in S and j in L):
                arc(i, h+j)
            else:
                arc(h+j, i)
    for y in range(2*h, len(rows)):
        for i in range(h):
            arc(y, i)
            if i == 0 and y % 2 == 0:
                arc(y, h+i)
            else:
                arc(h+i, y)
        for j in range(y+1, len(rows)):
            arc(y, j)
    assert sum(x.bit_count() for x in rows) == len(rows)*(len(rows)-1)//2
    assert all(edge(rows, i, h+i) and edge(rows, h+i, (i+1) % h) for i in range(h))
    assert min(x.bit_count() for x in rows+list(opposite(rows))) >= p
    assert prime(rows)
    print('prime example h', h, 'middle', length, 's', s, 'r', h, 'q', h+p*s,
          'minimum semidegree at least', p)


def main():
    basins()
    for m in [5, 7]:
        g, x, y = other['example'](m)
        print('quotient family', len(g), 'converse')
        profile(opposite(g), m, None)
        after = list(g)
        after[x] ^= 1 << y
        after[y] ^= 1 << x
        pre, post = other['cycles'](g), other['cycles'](after)
        assert (pre, post) == {5: (2573, 2612), 7: (138061, 138786)}[m]
        assert edge(g, 0, x) and edge(g, x, 1)
        print('r = 1 via x, increasing change', post-pre)
        assert all(not edge(g, j, i) for j in range(m, len(g)) if j != x for i in range(m))
    for h, length, s in [(5, 2, 1), (9, 12, 3), (13, 23, 5), (17, 35, 7)]:
        example(h, length, s)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
