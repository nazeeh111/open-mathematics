"""Direct checks on actual Latin position tables for the linear list bound."""

from collections import Counter
from itertools import combinations, product
from random import Random

from groups import perfect


def finish(block, n):
    """Complete the specified pairs of rows in the first c symbol columns."""
    p, c = len(block), len(block[0])
    assert c <= n-p
    assert all(len(set(row)) == c for row in block)
    graph = []
    for col in zip(*block):
        assert len(set(col)) == p
        graph.append(Counter(set(range(n))-set(col)))
    # dummies complete the graph to a regular bipartite multigraph
    d = n-p
    unused = [d-sum(t[r] for t in graph) for r in range(n)]
    assert min(unused) >= 0 and sum(unused) == (n-c)*d
    seq = [r for r, v in enumerate(unused) for _ in range(v)]
    for i in range(0, len(seq), d):
        graph.append(Counter(seq[i:i+d]))
    out = [row.copy() for row in block]
    out.extend(perfect(graph)[:c] for _ in range(d))
    assert not any(graph)
    return extend(out)


def extend(out):
    n, c = len(out), len(out[0])
    graph = [Counter(set(range(n))-set(row)) for row in out]
    for _ in range(n-c):
        for row, v in zip(out, perfect(graph)):
            row.append(v)
    latin(out)
    return out


def latin(p):
    n = len(p)
    ranks = list(range(n))
    assert all(sorted(row) == ranks for row in p)
    assert all(sorted(col) == ranks for col in zip(*p))
    # Also invert rows to the square whose cells are symbols.
    square = [[-1]*n for _ in range(n)]
    for r, row in enumerate(p):
        for s, pos in enumerate(row):
            square[r][pos] = s
    assert all(sorted(col) == ranks for col in zip(*square))


def rect(assign, r, s):
    i, j = r//2, s//2
    a = assign.get((i, j), 0) if i < j else 0
    return a if (r+s)%2 == 0 else -a


def test(ref, changed, c, assign):
    assert len(ref) == len(changed)
    for a, b in zip(ref, changed):
        latin(b)
        assert all(x[c:] == y[c:] for x, y in zip(a, b))
    # For every coefficient compare the actual integer change of full
    # distances with twice the prediction, without any parity rounding.
    for r, s in combinations(range(len(ref[0])), 2):
        val = sum(sum(abs(x-y) for x, y in zip(p[r][:c], p[s][:c]))
                  for p in changed)
        old = sum(sum(abs(x-y) for x, y in zip(p[r][:c], p[s][:c]))
                  for p in ref)
        assert val-old == 2*rect(assign, r, s)


def with_bits(p, orientations):
    q = [row.copy() for row in p]
    for i, row in enumerate(orientations):
        for j, b in enumerate(row):
            assert b in (-1, 1)
            if b < 0:
                for c in (2*j, 2*j+1):
                    q[2*i][c], q[2*i+1][c] = q[2*i+1][c], q[2*i][c]
    return q


def couple(p, orientations):
    return [with_bits(p, [[sgn*b for b in x] for x in orientations]) for sgn in (1, -1)]


def append_pair(block, i, l, r):
    assert l < r
    block[2*i].extend([l, r])
    block[2*i+1].extend([r, l])


def parity(x):
    return (-1)**(bin(x).count('1'))


def coarse(n, ell, rng):
    block = [[] for _ in range(2*ell)]
    d = n//4
    for j in range(ell):
        for i in range(ell):
            append_pair(block, i, i+j, i+j+d)
    p = finish(block, n)
    had = [[parity(x & y) for y in range(ell)] for x in range(ell)]
    base = couple(p, had)
    for _ in range(10):
        choices = [[rng.choice([-1, 1]) for _ in range(ell)] for _ in range(ell)]
        change = {(i, j): -(d-j+i)*sum(a*b for a, b in zip(choices[i], choices[j]))
                  for i, j in combinations(range(ell), 2)}
        test(base, couple(p, choices), 2*ell, change)


def code(g):
    k = 1
    while k*k < g:
        k *= 2
    assert k*k == g
    rows = []
    for t in range(g):
        u, v = divmod(t, k)
        row = [parity((x & y) ^ (u & x) ^ (v & y) ^ (u & v))
               for x, y in product(range(k), repeat=2)]
        assert sum(row) == k
        for previous in rows:
            assert sum(a*b for a, b in zip(previous, row)) == 0
        rows.append(row)
    return rows


def scales(n, G, first, upper, rng):
    a, b = 3, G
    gs = []
    g = G
    while g:
        gs.append(g)
        g //= 4
    c = 2*sum(gs)
    block = [[] for _ in range(2*(a+b))]
    z = 0
    for g in gs:
        for j in range(g):
            for i in range(a):
                append_pair(block, i, i+z, upper+i+z)
            for i in range(b):
                x = first+4*g*(i//g)+7*g+i%g+j
                assert a-1+z < x < x+2*g < upper+z
                append_pair(block, a+i, x, x+2*g)
            z += 1
    p = finish(block, n)
    codes = {g: code(g) for g in gs}

    def using(bits):
        signs = [[1]*z for _ in range(a)]
        for i in range(b):
            seq = [bits[g, i]*v for g in gs for v in codes[g][i%g]]
            signs.append(seq)
        return couple(p, signs)

    base = using({(g, i): 1 for g in gs for i in range(b)})
    for _ in range(4):
        choices = {(g, i): rng.choice([-1, 1]) for g in gs for i in range(b)}
        change = {(i, a+j): sum((1-choices[g, j])*2*g*sum(codes[g][0]) for g in gs)
                  for i in range(a) for j in range(b)}
        test(base, using(choices), c, change)


def terminal(n, rng):
    b, m = 4, 6
    p = [[] for _ in range(n)]
    spare = list(range(2*b+2, n))
    for j in range(m):
        x = n//3+2*j
        append_pair(p, 0, j, n-1-j)
        for i in range(b):
            append_pair(p, i+1, x+2*i, x+2*i+1)
        for labels, ranks in ((spare[:x-1], set(range(x))-{j}),
                              (spare[x-1:], set(range(x+2*b, n))-{n-1-j})):
            r = sorted(ranks)
            assert len(labels) == len(r)
            for _ in range(2):
                graph = [Counter(i for i, v in enumerate(r) if v not in p[u]) for u in labels]
                for u, idx in zip(labels, perfect(graph)):
                    p[u].append(r[idx])
    p = extend(p)
    base = [[1]*m]+[[1]*(m//2)+[-1]*(m//2) for _ in range(b)]
    for _ in range(10):
        req = [rng.randint(-m//2, m//2) for _ in range(b)]
        use = [[1]*m]+[[1]*(m//2-v)+[-1]*(m//2+v) for v in req]
        test([with_bits(p, base)], [with_bits(p, use)], 2*m,
             {(0, i+1): a for i, a in enumerate(req)})


def main():
    rng = Random(12021)
    for n in (88, 109):
        coarse(n, 8, rng)
        scales(n, 4, 14, n-16, rng)
        terminal(n, rng)
        print(n, "correlations, simultaneous scales and exact stars passed", flush=True)
    scales(277, 16, 27, 247, rng)
    print(277, "three simultaneous scales passed")


if __name__ == "__main__":
    main()
