"""Exact tests of two reversal directions. Run without -O. No external packages."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent


def arcs(g):
    return [(u, v) for u, row in enumerate(g) for v in range(len(g)) if row >> v & 1]


def read(name):
    return (HERE / name).read_text().splitlines()


def basins():
    small = read('score-basin-W.txt')
    large = read('score-basin-harden-check.txt')
    for n, rows, total, data in [
        (18, small[1], int(small[0].split()[1]), small[2:-1]),
        (27, large[0], int(large[1].split()[2]), read('score-basin-harden-all.txt')[:-2]),
    ]:
        g = tuple(map(int, rows.split()[1:]))
        assert len(g) == n
        delta = {}
        for line in data:
            u, v, *counts, d = map(int, line.split())
            if n == 18:
                assert counts == [total + d]
            else:
                assert counts[0] - 1 - counts[1] == d
            for s in range(3):
                a, b = (i // 3 * 3 + (i + s) % 3 for i in (u, v))
                assert (a, b) not in delta
                delta[a, b] = d
        assert set(delta) == set(arcs(g))
        yield g, total, delta


def regular():
    # Direct enumeration with a unique least vertex for the order-13 basin.
    n = 13
    g = tuple((2458 << i | 2458 >> (n-i)) & ((1 << n)-1) for i in range(n))
    def count(h):
        answer = 0
        for root in range(n-2):
            paths = {(1 << root, root): 1}
            for length in range(1, n-root+1):
                extend = {}
                for (seen, last), ways in paths.items():
                    if length >= 3 and h[last] >> root & 1:
                        answer += ways
                    choices = h[last] & ~seen & ~((1 << root)-1)
                    while choices:
                        bit = choices & -choices
                        key = seen | bit, bit.bit_length()-1
                        extend[key] = extend.get(key, 0) + ways
                        choices -= bit
                paths = extend
        return answer
    total = count(g)
    assert total == 1227986
    delta = {}
    for u, v in arcs(g):
        if u:
            continue
        h = list(g)
        h[u] ^= 1 << v
        h[v] ^= 1 << u
        d = count(h) - total
        for s in range(n):
            delta[s, (v+s) % n] = d
    assert sorted(set(delta.values())) == [int(line.split()[0])
                                           for line in read('score-basin-check.txt')[2:8]]
    return g, total, delta


def scaling(g, rounds=300):
    """Return exact candidate t_i values and a rational log-spread bound."""
    n = len(g)
    m = [[int(i == j) + 2*((g[i] >> j) & 1) for j in range(n)] for i in range(n)]
    def product(matrix, x):
        return [sum(v*w for v, w in zip(row, x)) for row in matrix]
    unit = 1 << 192
    b = [unit] * n
    for _ in range(rounds):
        a = [n*unit**2 // x for x in product(m, b)]
        b = [n*unit**2 // x for x in product(zip(*m), a)]
    a = [Fraction(1, x) for x in product(m, b)]
    D = [[a[i]*m[i][j]*b[j] for j in range(n)] for i in range(n)]
    assert all(sum(row) == 1 for row in D)
    eps = sum(abs(sum(col)-1) for col in zip(*D))
    p = min(x for row in D for x in row if x)
    error = 8*eps / p**2
    assert error < 1
    ratio = [x/y for x, y in zip(a, b)]
    return ratio, error


def levels(g):
    """Certify the ordering of a_i/b_i for the three symmetric fixtures."""
    n = len(g)
    ratio, error = scaling(g)
    order = sorted(set(ratio))
    for x, y in zip(order, order[1:]):
        assert (y-x)/y > 2*error
    ranks = [order.index(t) for t in ratio]
    # Every computed tie must be explained by a verified automorphism.
    shift = (lambda i: (i+1) % n) if n == 13 else (lambda i: 3*(i//3)+(i+1)%3)
    assert {(shift(u), shift(v)) for u, v in arcs(g)} == set(arcs(g))
    for i, j in combinations(range(n), 2):
        if ranks[i] == ranks[j]:
            assert n == 13 or i//3 == j//3
    return ranks, ratio, error


def boundary(g, winners):
    """Verify every input for the orbit comparison, including the full rotation."""
    core = ((26, 52, 41, 18, 36, 9) if len(g) == 18 else
            (218, 436, 361, 146, 292, 73, 282, 116, 169))
    h = len(core)
    assert tuple(x & ((1 << h)-1) for x in g[:h]) == core
    assert all((g[i] >> v) & 1 for i in range(3, h) for v in range(h, len(g)))
    assert set(winners) == {(i, h-3+(i+d)%3) for i in range(3) for d in (0, 1)}
    for start in range(len(g)):
        seen = {start}
        while True:
            q = seen | {v for u, v in arcs(g) if u in seen}
            if seen == q:
                break
            seen = q
        assert len(seen) == len(g)
    returns = sum((x & 7).bit_count() for x in g[h:])
    assert returns >= 10
    print('boundary', h, 'exterior-to-root arcs', returns, 'strong and rotation verified')


def report(g, total, delta):
    n = len(g)
    assert all(0 <= row < 1 << n and not (row >> i & 1) for i, row in enumerate(g))
    assert all(((g[i] >> j) ^ (g[j] >> i)) & 1 for i, j in combinations(range(n), 2))
    assert set(delta) == set(arcs(g))
    deg = [row.bit_count() for row in g]
    h = sorted(deg)
    density, size = min((Fraction(sum(h[:k])-k*(k-1)//2, k*(n-k)), k)
                        for k in range(1, n))
    order, t, error = levels(g)
    quotient = {(i, j): t[i]/t[j] for i, j in delta}
    top = max(quotient.values())
    winners = [e for e in delta if quotient[e] == top]
    # Error in a difference of two log quotients is at most 4*error.
    for e, value in quotient.items():
        if value != top:
            assert (top-value)/top > 4*error
        else:
            assert (order[e[0]], order[e[1]]) == (order[winners[0][0]], order[winners[0][1]])
    level = {e: delta[e] for e in delta if order[e[0]] > order[e[1]]}
    circ = {(u, v): n-2*(deg[u]-deg[v]) for u, v in delta}
    assert all(sum(w for (u, v), w in circ.items() if u == i) ==
               sum(w for (u, v), w in circ.items() if v == i) for i in range(n))
    print('n', n, 'cycles', total, 'min cut density', density, 'size', size)
    print('ranks', *order)
    print('descending arcs', sum(d < 0 for d in delta.values()), 'all changes sum', sum(delta.values()))
    print('level arcs', len(level), 'sum of changes', sum(level.values()))
    print('circulation minimum numerator', min(circ.values()), 'weighted sum numerator',
          sum(circ[e]*d for e, d in delta.items()))
    print('maximal ratios', len(winners), 'delta range', min(delta[e] for e in winners),
          max(delta[e] for e in winners))
    assert all(delta[e] < 0 for e in winners)
    d, u, v = min((delta[u, v], u, v) for u, v in winners)
    print('reversal', u, v, 'delta', d, 'new total', total+d)
    assert sum(level.values()) < 0 or (min(circ.values()) >= 0 and
                                     sum(circ[e]*delta[e] for e in delta) < 0)
    if n > 13:
        boundary(g, winners)
        root = [delta[i, (i+1)%3] for i in range(3)]
        assert min(root) > 0
        print('root deltas', *root)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled.')
    for record in (*basins(), regular()):
        report(*record)
