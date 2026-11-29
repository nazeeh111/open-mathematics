"""Check the 3 x 6 propagation obstruction by directed order enumeration."""
from closure import close, maekawa, problem
from itertools import combinations

LABELS = '001010000111101000010000110'


def valid_orders(vertices, edges):
    pairs = [(a,b,c,d) for (a,b,s),(c,d,t) in combinations(edges,2) if s == t]
    rank = {}
    def search():
        if len(rank) == len(vertices):
            yield tuple(rank)
        for v in vertices:
            if v in rank or any(a not in rank for a,b,_ in edges if b == v):
                continue
            rank[v] = len(rank)
            if all(not (rank[a] < rank[c] < rank[b] < rank[d] or
                        rank[c] < rank[a] < rank[d] < rank[b])
                   for a,b,c,d in pairs if all(x in rank for x in (a,b,c,d))):
                yield from search()
            del rank[v]
    yield from search()


def check():
    n = 6
    assert maekawa(n, LABELS)
    arcs, pairs = problem(n, LABELS)
    reach = close(n, arcs, pairs)
    assert reach is not None
    print('comparisons at propagation fixed point:', sum(r.bit_count() for r in reach))
    for a,b in [(0,3),(3,0)]:
        assert close(n, arcs + [(a,b,None)], pairs) is None
        print(f'propagation contradiction after adding {a} < {b}')
    for start, end in ((0, 2*n),(n, 3*n),(0, 3*n)):
        edges = [e for e in arcs if start <= min(e[:2]) and max(e[:2]) < end]
        orders = list(valid_orders(range(start,end), edges))
        print('rows starting at cell', start, 'of', end-start, 'cells:', len(orders), 'orders')
        mids = {tuple(v for v in order if n<=v<2*n):order for order in orders}
        if start == 0 and end == 2*n:
            upper = mids
        if start == n:
            common = sorted(upper.keys() & mids.keys())
            print('common middle orders:', len(common))
            if common:
                print('strip witnesses:', upper[common[0]], mids[common[0]])
        if end-start == 3*n:
            assert not orders


if __name__ == '__main__':
    check()
