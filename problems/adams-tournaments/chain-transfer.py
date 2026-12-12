"""One-error and multi-letter checks on transitive chains in tournaments.

The labels in a cyclic order are distinct. A single missing arc in a
2-cycle is the augmented direct input. Arithmetic for the weights and
density test is rational.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import prod
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parent


def arc(g, i, j):
    return (g[i] >> j) & 1


def steps(w):
    return zip(w, w[1:]+w[:1])


def rotate(w):
    t = w.index(min(w))
    return w[t:]+w[:t]


def subsets(w):
    for r in range(1, len(w)+1):
        yield from combinations(w, r)


def orders(q):
    for sub in subsets(tuple(range(q))):
        if len(sub) > 1:
            for tail in permutations(sub[1:]):
                yield (sub[0],)+tail


def profile(g, chain):
    assert all(arc(g, i, j) for i, j in combinations(chain, 2))
    X = set(range(len(g)))-set(chain)
    p = {i: F(2*r+1, 2) for r, i in enumerate(chain)}
    rho = {v: 0 for v in chain}
    for x in X:
        p[x] = sum(arc(g, i, x) for i in chain)
        rho[x] = max([1]+[abs(p[i]-p[x]) for i in chain
                         if arc(g, i, x) != (p[i] < p[x])])
    return X, p, rho


def parameters(X, p, rho, t):
    d = {i: abs(v-t) for i, v in p.items()}
    assert all(d.values())
    D = max(F(i+1)/x for i, x in enumerate(sorted(d[x] for x in X)))
    E = {x for x in X if d[x] <= 2*rho[x]}
    U = max(F(rho[x])/d[x] for x in X)
    return d, D, E, U


def gaps(word, X):
    piv = tuple(i for i in word if i in X)
    for i, j in steps(piv):
        a = word.index(i)
        w = word[a+1:]+word[:a+1]
        yield i, j, w[:w.index(j)]


def recover(out, block, address, X, p, a, b):
    # What gets passed to the inverse is the pattern, and one of the
    # remaining gaps or the unused option for each letter.
    stripped = tuple(v for v in out if v not in block)
    assert (a, b) in steps(stripped)
    rec = []
    for x, y, sub in gaps(stripped, X):
        extra = tuple(w for w, place in address.items() if place == x)
        rec.extend((x, *sorted(sub+extra, key=p.get)))
    return rotate(tuple(rec))


def check(g, chain, t, source, counts, bulk=True):
    X, p, rho = profile(g, chain)
    d, D, E, U = parameters(X, p, rho, t)
    def cross(w):
        return sum(p[u] > t > p[v] for u, v in steps(w))
    inv = Counter()
    weight_by_pattern = Counter()
    for path in source:
        a, b = path[-1], path[0]
        assert p[a] < t < p[b] and arc(g, b, a)
        assert all(arc(g, x, y) for x, y in zip(path, path[1:]))
        ell = d[a]+d[b]
        J = tuple(w for w in chain if arc(g, a, w) and arc(g, w, b))
        assert len(J) >= ell and min(ell, len(J)) >= 1/D
        assert all(d[w] <= (1+U)*ell for w in J)
        k = cross(path)
        M = k+len(E)+1
        assert k >= 1
        adjacent = {w: set() for w in J}
        for x, y in steps(path):
            if x in X and y in J:
                adjacent[y].add(x)
            if y in X and x in J:
                adjacent[x].add(y)
        old = {}
        protect = set()
        for x, y, sub in gaps(path, X):
            if sub and p[x] < t < p[y]:
                protect.add(sub[0])
            for i in sub:
                old[i] = x
        assert len(protect) <= k
        candidates = [w for w in J if all(x not in E and d[x] > 2*d[w]
                                           for x in adjacent[w])]
        counts['inputs'] += 1
        if len(path) == 2:
            counts['digons'] += 1

        def move(block, many):
            counts['multi' if many else 'single'] += 1
            out = tuple(v for v in path if v not in block)+block
            out = rotate(out)
            assert len(out) >= 3 and len(set(out)) == len(out)
            assert k == cross(out)
            broken = [(i, j) for i, j in steps(out) if not arc(g, i, j)]
            address = {w: old.get(w) for w in block}
            if broken:
                assert not many and len(broken) == 1
                x, y = broken[0]
                assert {x, y} <= X-E and p[x] < t < p[y]
                assert address == {block[0]: x}
                assert min(d[x], d[y]) > 2*d[block[0]]
                counts['transfer'] += 1
            else:
                counts['actual'] += 1
            assert recover(out, block, address, X, p, a, b) == rotate(path)
            key = out, a, b, block
            if not many:
                inv[key] += 1
                bound = 1 if broken else 1+2*len(E)+4*D*d[block[0]]+k
                assert inv[key] <= bound
            else:
                w = F(M)/prod(2*(1+2*len(E)+k+4*D*d[u]) for u in block)
                weight_by_pattern[key] += w
                assert weight_by_pattern[key] <= F(M, 2**len(block))
                counts['largest-subset'] = max(counts['largest-subset'], len(block))

        for w in candidates:
            move((w,), False)
        if bulk:
            for side in (False, True):
                on_side = tuple(w for w in candidates
                                if w not in protect and (p[w] < t) == side)
                for block in subsets(on_side):
                    move(block, True)


def small():
    counts = Counter()
    n = 5
    turns = list(orders(n))
    masks = run_path(str(ROOT/'shore-records.py'))['tournament']
    for mask in range(1 << 10):
        g = masks(n, mask)
        # Every transitive triple on the five labels is tried.
        for S in combinations(range(n), 3):
            chain = tuple(sorted(S, key=lambda i: sum(arc(g, v, i) for v in S)))
            if not all(arc(g, i, j) for i, j in combinations(chain, 2)):
                continue
            X, p, rho = profile(g, chain)
            counts['chains'] += 1
            paths = []
            for q in turns:
                wrong = [(i, j) for i, j in steps(q) if not arc(g, i, j)]
                if len(wrong) != 1:
                    continue
                i, j = wrong[0]
                if p[i] < p[j]:
                    pos = q.index(j)
                    paths.append(q[pos:]+q[:pos])
            for t in (F(3, 4), F(5, 4), F(7, 4), F(9, 4)):
                check(g, chain, t, [w for w in paths if p[w[-1]] < t < p[w[0]]], counts)
    assert counts['digons'] and counts['multi'] and counts['single']
    print('all order-five tournaments', *[f'{k}={counts[k]}' for k in sorted(counts)])


def wide():
    m = 24
    chain = tuple(range(m))
    X = list(range(m, m+4))
    left, a, b, right = X
    g = [0]*(m+4)
    for u, v in combinations(chain, 2):
        g[u] |= 1 << v
    for x, cut in zip(X, (0, 4, 20, 24)):
        for i in chain:
            if i < cut:
                g[i] |= 1 << x
            else:
                g[x] |= 1 << i
    for u, v in combinations(X, 2):
        g[v] |= 1 << u
    # In the first path the singleton transfer produces another error.
    t = F(49, 4)
    paths = [(b, left, 12, right, a), (b, left, 10, 12, 13, 16, right, a)]
    counts = Counter()
    check(g, chain, t, paths, counts)
    assert counts['transfer'] and counts['largest-subset'] >= 7
    print('four pivots', *[f'{k}={counts[k]}' for k in sorted(counts)])


def longest(g):
    # Source recursion with a cardinality upper bound. Ties are broken
    # by taking the lexicographically first chain of maximum size.
    best = ()
    def visit(prefix, mask):
        nonlocal best
        if len(prefix) > len(best):
            best = prefix
        if len(prefix)+mask.bit_count() <= len(best):
            return
        choices = mask
        while choices:
            i = (choices & -choices).bit_length()-1
            visit(prefix+(i,), mask & g[i])
            choices &= choices-1
    visit((), (1 << len(g))-1)
    return best


def basins():
    for g, total, changes in run_path(str(ROOT/'dense-cuts.py'))['basins']():
        chain = longest(g)
        X, p, rho = profile(g, chain)
        m = len(chain)
        grid = []
        for a in range(1, 4*m, 2):
            t = F(a, 4)
            if min(p.values()) < t < max(p.values()):
                d, D, E, U = parameters(X, p, rho, t)
                grid.append((D*(1+len(E)+U), t))
        best, t = min(grid)
        F0 = [(i, j) for i, j in changes if p[j] < t < p[i]]
        drops = sum(changes[e] < 0 for e in F0)
        print('basin', len(g), 'total', total, 'chain', chain,
              'k', len(X), 'W', sum(rho.values()))
        print('tested cuts', len(grid), 'least D(1+R+U)', best, 'at', t,
              'backward arcs', len(F0), 'decreasing', drops,
              'sum', sum(changes[e] for e in F0))
        assert best > F(1, 4096)
        trials = []
        for b, a in F0:
            trials.append((b, a))
            trials.extend((b, z, a) for z in range(len(g))
                          if arc(g, b, z) and arc(g, z, a))
        counts = Counter()
        check(g, chain, t, trials, counts, bulk=False)
        print('one-step and two-step paths',
              *[f'{k}={counts[k]}' for k in sorted(counts)])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    wide()
    basins()
    small()
