"""Finite controls for the repair lemma, local insertion and basin splits.

All tests use simple cyclic orders. The repair calculation contracts each
uncut path to its last row. The weighted boundary calculation reads the
original all-length change from the certified tables for each single arc.
"""
from collections import Counter
from itertools import chain, combinations, permutations, product
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parent
lib = run_path(str(ROOT/'shore-records.py'))
orders, steps, tournament = (lib[k] for k in ('orders', 'steps', 'tournament'))


def orbit(g, start):
    v = start
    order = []
    while True:
        order.append(v)
        v = g[v]
        if v == start:
            return order


def switching(t):
    # All normalized patterns of visited triples, represented in tour
    # order within each triple. The other triples consist of fixed points.
    triples = [tuple(range(3*i, 3*i+3)) for i in range(t)]
    x = 3*t
    rows = tuple(range(x+1))
    stats = Counter()
    for a in range(t+1):
        for order in permutations(range(t), a):
            stats['patterns'] += 1
            active = (x, *chain.from_iterable(triples[i] for i in order))
            f = list(rows)
            for i, j in steps(active):
                f[i] = j
            y = f[x]
            blocks = [tuple(f[r] for r in triples[(i+1) % t]) for i in range(t)]
            blocks[-1] += (y,)
            allowed = [set(blocks[min(i//3, t-1)]) for i in rows]
            legal = 0
            for segments in product(*map(permutations, blocks)):
                stats['matchings'] += 1
                g = list(chain.from_iterable(segments))
                cycle = orbit(g, x)
                if len(cycle) != len(rows):
                    continue
                stats['tours'] += 1
                if g[x] != y:
                    legal += 1
                    assert g.index(y) in triples[-1]
                    continue
                assert x != y
                last = [u for u in cycle if u in triples[-1]]
                for r, s in combinations(last, 2):
                    h = g.copy()
                    h[x], h[r], h[s] = g[r], g[s], g[x]
                    assert h[x] != y and h.index(y) == s
                    assert all(h[u] in allowed[u] for u in rows)
                    assert len(orbit(h, x)) == len(rows)
                    stats['corrections'] += 1
            assert legal
    print('triples', t, *[f'{k}={stats[k]}' for k in sorted(stats)])


def feedback(g, h):
    # Choose the last label. Its wins over earlier labels are backward.
    best = [0]
    for mask in range(1, 1 << h):
        best.append(min(best[mask ^ (1 << v)] + (mask & g[v]).bit_count()
                        for v in range(h) if mask >> v & 1))
    return best[-1]


def split_test(g, total, changes):
    n = len(g)
    h = 6 if n == 18 else 9
    D = (1 << h)-1
    X = ((1 << n)-1) ^ D
    ext = range(h, n)
    incoming = tuple(((1 << n)-1) ^ row ^ (1 << i) for i, row in enumerate(g))
    assert sum(i < 3 and j < 3 and c > 0 for (i, j), c in changes.items()) == 3
    # Evaluate every P,Y split of the same exterior. The summand for
    # moving v from Y to P consists of a fixed part and a deduction for
    # each other vertex already in P, regardless of their orientation.
    weights = [[changes.get((i, j), changes.get((j, i), 0)) for j in range(n)]
               for i in range(n)]
    q0 = sum((g[i] & D).bit_count() for i in ext)
    w0 = sum(c for (i, j), c in changes.items() if j < h <= i)
    dq, dw = [], []
    for v in ext:
        dq.append(incoming[v].bit_count() - (g[v] & D).bit_count())
        dw.append(sum(c for (i, j), c in changes.items() if j == v)
                  - sum(c for (i, j), c in changes.items() if i == v and j < h))
    size = 1 << (n-h)
    Q, W = [0]*size, [0]*size
    Q[0], W[0] = q0, w0
    mind, achiever = n, None
    for m in range(size):
        if m:
            a = (m & -m).bit_length()-1
            prev = m & (m-1)
            Q[m] = Q[prev]+dq[a]-prev.bit_count()
            w = W[prev]+dw[a]
            p = prev
            while p:
                w -= weights[h+a][h+(p & -p).bit_length()-1]
                p &= p-1
            W[m] = w
        P, Y = m << h, X ^ (m << h)
        # For the maximum incidence it suffices to consider a split
        # until it is known to be no better than the current minimum.
        d = 0
        for i in range(n):
            if i < h:
                degree = (g[i] & P).bit_count() + (incoming[i] & Y).bit_count()
            elif P >> i & 1:
                degree = (incoming[i] & (D | Y)).bit_count()
            else:
                degree = (g[i] & (D | P)).bit_count()
            d = max(d, degree)
            if d >= mind:
                break
        if d < mind:
            mind, achiever = d, m

    # Independently expand the minimizing and extremal records as sets
    # of arcs. Each contribution is for one reversal in the original T.
    imin, imax = Q.index(min(Q)), W.index(max(W))
    for m in {0, size-1, imin, imax, achiever, W.index(min(W))}:
        side = [1]*h+[0 if m >> (v-h) & 1 else 2 for v in ext]
        F = [(i, j) for i, j in changes if side[i] > side[j]]
        assert len(F) == Q[m] and sum(changes[e] for e in F) == W[m]
        d = max(Counter(chain.from_iterable(F)).values())
        assert d >= mind and (m != achiever or d == mind)
    print('basin', n, 'total', total, 'h', h, 'b(D)', feedback(g, h),
          'splits', size, 'min q', Q[imin], 'min d', mind,
          'max sum', W[imax], 'nonnegative sums', sum(w >= 0 for w in W))
    print('P masks (original labels) for min q, min d, max sum',
          imin << h, achiever << h, imax << h)
    # A split with no decreasing backward arc must put each exterior
    # tail of a decreasing arc into D in P, and each exterior head of
    # a decreasing arc out of D in Y. A decreasing exterior arc i->j
    # imposes the implication j in P => i in P.
    force_p = sum(1 << i for i in ext if any(changes.get((i, j), 0) < 0 for j in range(h)))
    force_y = sum(1 << i for i in ext if any(changes.get((j, i), 0) < 0 for j in range(h)))
    bad = [(1 << i, 1 << j) for (i, j), w in changes.items()
           if i >= h and j >= h and w < 0]
    safe = 0
    for m in range(size):
        P = m << h
        if force_p & ~P or force_y & P:
            continue
        if all(P & i or not P & j for i, j in bad):
            assert W[m] >= 0
            safe += 1
            # In the certified examples the constraints from D already
            # force every exterior letter and the exceptional split is
            # also one of maximum sum.
            assert P == force_p and X ^ P == force_y and W[m] == W[imax]
            side = [1]*h+[0 if P >> v & 1 else 2 for v in ext]
            F = [(i, j) for i, j in changes if side[i] > side[j]]
            assert len(F) == Q[m] and min(changes[e] for e in F) > 0
            print('exceptional split P', [v for v in ext if P >> v & 1],
                  'q', len(F), 'smallest increase', min(changes[e] for e in F))
    assert safe == 1
    print('splits without any decreasing backward arc', safe)
    return h, achiever << h


def insertion(g, colors, cycles, stats):
    """Form the actual records, insert each allowed arc and invert.

    An H singleton is included in the record even if the tour omitted it.
    A node is stored as an ordered tuple of its labels, with no links
    between nodes specified. None denotes a missing piece before a split.
    """
    H = {v for v, c in enumerate(colors) if c == 'H'}
    F = [(i, j) for i in range(len(g)) for j in range(len(g))
         if g[i] >> j & 1 and colors[i]+colors[j] in ('HP', 'YH', 'YP')]

    def cut(i, j):
        return colors[i] != 'Y' and colors[j] != 'P'

    def words(rec):
        return sum((colors[w[0]] == 'Y') + (colors[w[-1]] == 'P') for w in rec)

    def validate(rec):
        used = set()
        for w in rec:
            assert w and set(w).isdisjoint(used) and len(w) == len(set(w))
            used.update(w)
            assert colors[w[0]] != 'P' and colors[w[-1]] != 'Y'
            assert all(not cut(i, j) and (g[i] >> j & 1) for i, j in zip(w, w[1:]))
        assert H <= used

    records = set()
    for tour in cycles:
        if H.isdisjoint(tour) or any(not (g[i] >> j & 1) for i, j in steps(tour)):
            continue
        first = next(b for b in range(len(tour)) if cut(tour[b-1], tour[b]))
        nodes = []
        for v in tour[first:]+tour[:first]:
            if not nodes or cut(nodes[-1][-1], v):
                nodes.append(())
            nodes[-1] += (v,)
        nodes.extend((i,) for i in H-set(tour))
        records.add(tuple(sorted(nodes)))
    stats['records'] += len(records)
    counts = Counter()
    for rec in sorted(records):
        k = words(rec)
        validate(rec)
        blocked = set()
        for w in rec:
            for i, j in zip(w, w[1:]):
                if colors[i] != colors[j]:
                    blocked.update((i, j))
        for i, j in F:
            if i in blocked or j in blocked:
                continue
            shape = colors[i]+colors[j]
            nodes = list(rec)
            old_y = old_p = None
            if colors[i] == 'Y':
                pos = next((p for p, w in enumerate(nodes) if i in w), None)
                head = (i,)
                if pos is not None:
                    b = nodes[pos].index(i)+1
                    head, nodes[pos] = nodes[pos][:b], nodes[pos][b:]
                    old_y = nodes[pos][0]
            if colors[j] == 'P':
                pos = next((p for p, w in enumerate(nodes) if j in w), None)
                tail = (j,)
                if pos is not None:
                    b = nodes[pos].index(j)
                    nodes[pos], tail = nodes[pos][:b], nodes[pos][b:]
                    old_p = nodes[pos][-1]
            if shape == 'HP':
                p = next(p for p, w in enumerate(nodes) if w[-1] == i)
                nodes[p] += tail
            elif shape == 'YH':
                p = next(p for p, w in enumerate(nodes) if w[0] == j)
                nodes[p] = head+nodes[p]
            else:
                if any(i in w and j in w for w in rec):
                    stats['same-node'] += 1
                nodes.append(head+tail)
            new = tuple(sorted(nodes))
            validate(new)
            assert len(new) == len(rec) + (shape == 'YP')
            assert words(new) == k+1+(shape == 'YP')
            stats[shape] += 1
            counts[new, shape] += 1

            # The inserted adjacency and up to two remaining word ends
            # are all that the inverse is allowed to see.
            undo = list(new)
            index = next(p for p, w in enumerate(undo) if (i, j) in zip(w, w[1:]))
            node = undo.pop(index)
            b = node.index(j)
            if i in H:
                undo.append(node[:b])
            elif old_y is not None:
                p = next(p for p, w in enumerate(undo) if w[0] == old_y)
                undo[p] = node[:b]+undo[p]
            else:
                assert b == 1
            if j in H:
                undo.append(node[b:])
            elif old_p is not None:
                p = next(p for p, w in enumerate(undo) if w[-1] == old_p)
                undo[p] += node[b:]
            else:
                assert len(node[b:]) == 1
            assert tuple(sorted(undo)) == rec
    for (new, shape), n in counts.items():
        k1 = words(new)
        assert n <= k1*(k1+1)**(1+(shape == 'YP'))


def main():
    for t in (2, 3, 4):
        switching(t)
    stats = Counter()
    tours = list(orders(range(5), least=3))
    for mask in range(1024):
        insertion(tournament(5, mask), 'HYYPP', tours, stats)
    assert all(stats[k] for k in ('same-node', 'HP', 'YP', 'YH'))
    print('order 5', *[f'{k}={stats[k]}' for k in sorted(stats)])
    for g, total, changes in run_path(str(ROOT/'dense-cuts.py'))['basins']():
        h, P = split_test(g, total, changes)
        # Triangles meeting D suffice for this record test. The change
        # values in split_test use every length, as in the original problem.
        triangles = [(i, j, k) for i in range(h)
                     for j, k in permutations(range(i+1, len(g)), 2)]
        stats = Counter()
        colors = 'H'*h+''.join('P' if P >> j & 1 else 'Y' for j in range(h, len(g)))
        insertion(g, colors, triangles, stats)
        print('triangle records and insertions at minimum d',
              *[f'{k}={stats[k]}' for k in sorted(stats)])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
