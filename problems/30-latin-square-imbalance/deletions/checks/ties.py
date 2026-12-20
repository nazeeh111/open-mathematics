"""Regression for cut ties. The negative control deliberately drops some arcs."""
from random import Random
from repair import perfect, colour, validate, Flow


def check():
    p, N, n, w = 211, 105, 98, 4
    q = perfect(p)
    exclude = {1, 2, 3, 5, 8, 13, 21}
    cols = {1, 3, 4, 7, 11, 18, 29}
    a = [[n*(2*t+1) for j, t in enumerate(row, 1) if j not in cols]
         for i, row in enumerate(q, 1) if i not in exclude]
    borders = [0, 21, 49, 77, n]
    layer = [[sum(v >= 2*N*k for k in borders[1:-1]) for v in row] for row in a]

    def transfer(k, drop):
        ties = sum(v == 2*N*k for row in a for v in row)
        demand = [sum(v < 2*N*k for v in row)-k for row in a]
        demand.extend(k-sum(v < 2*N*k for v in col) for col in zip(*a))
        source, sink = 2*n, 2*n+1
        net = Flow(sink+1)
        assert sum(demand) == 0
        for i, d in enumerate(demand):
            if d > 0:
                net.edge(source, i, d)
            if d < 0:
                net.edge(i, sink, -d)
        arcs = []
        for i, row in enumerate(a):
            for j, v in enumerate(row):
                if 2*N*(k-w) <= v < 2*N*k:
                    arcs.append((i, j, 1, net.edge(i, n+j, 1)))
                if 2*N*k+int(drop) <= v < 2*N*(k+w):
                    arcs.append((i, j, -1, net.edge(n+j, i, 1)))
        sent = net.send(source, sink)
        if not drop:
            for i, j, s, e in arcs:
                if e[1] == 0:
                    layer[i][j] += s
        return ties, sent, sum(max(0, d) for d in demand)

    bad = transfer(21, True)
    assert bad == (92, 56, 57), bad
    good = [transfer(k, False) for k in borders[1:-1]]
    assert [t for t, _, _ in good] == [92, 91, 91]
    assert all(f == d for _, f, d in good)
    gen = Random(417)
    out = [[-1]*n for _ in a]
    for t, (lo, hi) in enumerate(zip(borders, borders[1:])):
        cells = [(i, j) for i in range(n) for j in range(n) if layer[i][j] == t]
        assert len(cells) == (hi-lo)*n
        for i, j, v in colour(n, n, cells, list(range(lo, hi)), gen):
            out[i][j] = v
    validate(out)
    print("order", n, "ties, routed, demand", good, "negative control", bad)


if __name__ == "__main__":
    check()
