"""Four colors on subdivisions. Edges are indexed and parallel copies stay distinct."""
from collections import defaultdict
from itertools import permutations, product

from pilot import accepts_constraints, direct_accepts, named_constraints


def once(edges, matching):
    """Edges are oriented from U to V. The supplied factor omits every two-cycle."""
    halves = [[None, None] for _ in edges]
    ordinary = defaultdict(list)
    special = {}
    for i, (u, v) in enumerate(edges):
        for x in (u, v):
            if i in matching:
                assert x not in special
                special[x] = i
            else:
                ordinary[x].append(i)
    assert set(special) == set(ordinary) and all(len(a) == 2 for a in ordinary.values())
    unseen = {v for _, v in edges}
    while unseen:
        start = min(unseen)
        v = start
        outgoing = ordinary[v][0]
        cycle = []
        while v in unseen:
            unseen.remove(v)
            u = edges[outgoing][0]
            onward, = (i for i in ordinary[u] if i != outgoing)
            w = edges[onward][1]
            cycle.append((v, outgoing, u, onward, w))
            v = w
            outgoing, = (i for i in ordinary[v] if i != onward)
        assert v == start and len(cycle) >= 2
        labels = {row[0]: i%2 for i,row in enumerate(cycle)}
        if len(cycle)%2:
            labels[cycle[-1][0]] = 2
        for v, outgoing, u, onward, w in cycle:
            a,b = labels[v],labels[w]
            assert a != b
            halves[outgoing][0], halves[onward][0] = a,b
            halves[special[u]][0] = 3-a-b
            halves[special[v]][1] = 3
            other, = (i for i in ordinary[v] if i != outgoing)
            halves[outgoing][1] = 3-a-b
            halves[other][1] = b
    return halves


def long_word(a,b,n):
    """Distinct first labels at each hub are chosen from 0,1,2."""
    if n == 3:
        return [a,3,b]
    if n == 4:
        return [a,3,(b+1)%3,b]
    if n == 5:
        return [a,3,next(c for c in range(3) if c not in (a,b)),3,b]
    if n < 3:
        raise ValueError('expected thread length at least three')
    return [a,3]+[i%3 for i in range(n-4)]+[3,b]


def prescribed_word(first, last, n):
    """Join two prescribed ordered boundary pairs, starting at length six."""
    if n < 6:
        raise ValueError('expected length at least six')
    a,b = first
    period = [a,b,next(c for c in range(4) if c not in first)]
    repeats, rem = divmod(n-6,3)
    for mid in product(range(4), repeat=2+rem):
        w = [*first,*mid,*last]
        if (len(set(w[:3])) == len(set(w[-3:])) == 3
            and all(x != y for x,y in zip(w,w[1:]))
            and all(len(set(w[i:i+4])) >= 3 for i in range(len(w)-3))):
            return period*repeats + w
    raise AssertionError('no compatible word')


def expand(edges, words):
    nxt = max(v for edge in edges for v in edge)+1
    graph, coloring = [], []
    for (u,v), word in zip(edges, words, strict=True):
        internal = list(range(nxt,nxt+len(word)-1))
        nxt += len(internal)
        path = [u,*internal,v]
        graph.extend(zip(path,path[1:]))
        coloring.extend(word)
    return graph,coloring


def check(edges, words):
    graph,colors = expand(edges,words)
    assert accepts_constraints(named_constraints(graph), colors)
    assert direct_accepts(graph,colors)
    return graph,colors


if __name__ == '__main__':
    k33 = list(product(range(3),range(3,6)))
    square = [(0,2),(1,2),(1,3),(0,3),(0,2),(1,3)]
    for edges, matching in [(k33,{0,4,8}), (square,{4,5})]:
        _, colors = check(edges, once(edges,matching))
        print('once-subdivision:', colors)
    # A loop in the suppressed description represents a returning thread.
    edges = [(0,0),(0,1),(1,1)]
    _, colors = check(edges,[long_word(0,1,4),long_word(2,0,3),long_word(1,2,5)])
    print('returning threads:', colors)
    for n in (3,4,5,6,7,8):
        check([(0,1)]*3, [long_word(i,i,n) for i in range(3)])
    print('parallel threads of lengths 3 through 8 verified')

    for first in permutations(range(4),2):
        for last in permutations(range(4),2):
            for n in range(6,12):
                w = prescribed_word(first,last,n)
                assert len(w)==n and tuple(w[:2])==first and tuple(w[-2:])==last
                assert all(a!=b for a,b in zip(w,w[1:]))
                assert all(len(set(w[i:i+4]))>=3 for i in range(n-3))
    print('all prescribed boundary pairs joined at lengths 6 through 11')

    bits = [int(x) for x in '00001110111100']
    heawood = [(i,7+(i+d)%7) for i in range(7) for d in (0,1,3)]
    internal = [e for e in heawood if bits[e[0]] == bits[e[1]]]
    assert len(internal) == 6 and len({v for e in internal for v in e}) == 12
    neighbors = defaultdict(list)
    for u,v in heawood:
        if (u,v) not in internal:
            neighbors[u].append(v)
            neighbors[v].append(u)
    assert sorted(v for v,ns in neighbors.items() if len(ns)==3) == [1,10]
    seen = {1,10}
    for v in neighbors[1]:
        u = 1
        for _ in range(2):
            assert v not in seen
            seen.add(v)
            u,v = v,next(w for w in neighbors[v] if w!=u)
        assert v == 10
    rest = set(neighbors)-seen
    start = min(rest)
    u,v = start,neighbors[start][0]
    for _ in range(5):
        rest.remove(v)
        u,v = v,next(w for w in neighbors[v] if w!=u)
    assert rest=={start} and v==start
    print('Heawood partition: three length-three threads and a six-cycle')
