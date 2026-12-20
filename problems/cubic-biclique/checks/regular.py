#!/usr/bin/env python3
"""Exact regression tests. Any row can be rerun with --graph and --model.

The double-cover comparison is diagnostic only. The theorem uses the
comparison with K(3,3). No external packages are needed.
"""
import argparse
from collections import Counter
from itertools import combinations, product
from math import prod

from irregular import biclique, brute, check_graph, inertia, integer_interaction


def graph(n, edges):
    edges = tuple(sorted(tuple(sorted(e)) for e in edges))
    assert check_graph(n, edges) == (3,)*n
    # A different test via the Boolean adjacency matrix.
    adj = [[0]*n for _ in range(n)]
    for i, j in edges:
        adj[i][j] = adj[j][i] = 1
    assert len(edges)*2 == 3*n and all(sum(row) == 3 for row in adj)
    assert all(not row[i] for i, row in enumerate(adj))
    return n, edges


def cover(g):
    n, edges = g
    return graph(2*n, [(u, n+v) for a,b in edges for u,v in ((a,b),(b,a))])


def inflate(g, vertices):
    """Replace designated vertices by triangles, one distinct port per edge."""
    n, edges = g
    chosen = set(vertices)
    assert chosen <= set(range(n))
    ends, links = {}, []
    for v in sorted(chosen):
        ports = [v,n,n+1]
        n += 2
        links.extend(combinations(ports,2))
        for port,e in zip(ports, [i for i,uv in enumerate(edges) if v in uv], strict=True):
            ends[v,e] = port
    links.extend((ends.get((u,i),u), ends.get((v,i),v)) for i,(u,v) in enumerate(edges))
    return graph(n,links)


def examples():
    k4 = graph(4, combinations(range(4),2))
    k33 = graph(6, product(range(3),range(3,6)))
    cube = graph(8, [(i,i^d) for i in range(8) for d in (1,2,4) if i < (i^d)])
    diamond = [(0,1),(0,2),(0,3),(1,2),(1,3)]
    pair = graph(8, diamond + [(u+4,v+4) for u,v in diamond] + [(2,6),(3,7)])
    # Four triangles. The external matching includes two edges in parallel
    # between triangle pairs when each triangle is contracted.
    two = graph(12, [e for i in range(0,12,3) for e in combinations(range(i,i+3),2)]
                + [(0,3),(1,4),(2,8),(5,11),(6,9),(7,10)])
    mixed = graph(10, list(k4[1])+[(4+i,4+j) for i,j in k33[1]])
    return {'empty':graph(0, []), 'K4':k4, 'K33':k33, 'disjoint':mixed,
            'cube':cube, 'ladder':graph(8, [(i,(i+1)%8) for i in range(8)]
                                      + [(i,i+4) for i in range(4)]),
            'diamonds':pair, 'one-triangle':inflate(cube,[0]),
            'adjacent':inflate(cube,[0,1]), 'k0':inflate(k4,range(4)),
            'k1':two, 'k2':inflate(k4,[0])}


def models():
    def gram(c, rows):
        return [[c - sum(a*b for a,b in zip(u,v)) for v in rows] for u in rows]
    return {'rank-one':[[1,3],[3,9]], 'zero-row':[[0,2,0],[2,0,0],[0,0,0]],
            'hard-core':[[1,2],[2,0]], 'color':gram(1,[(1,0,0),(0,1,0),(0,0,1)]),
            'asymmetric-law':gram(2,[(1,0),(0,1),(-1,-1)]),
            'singular':gram(5,[(2,0),(-1,1),(0,1),(-1,-2)]),
            'irregular-H':integer_interaction()}


def char_inertia(h):
    """Newton identities, then sign changes for a real-rooted polynomial."""
    n = len(h)
    assert list(map(list,zip(*h))) == h
    a = [[int(i==j) for i in range(n)] for j in range(n)]
    traces, coeffs = [0], [1]
    for i in range(1,n+1):
        a = [[sum(x*y for x,y in zip(r,c)) for c in zip(*h)] for r in a]
        traces.append(sum(a[j][j] for j in range(n)))
        z = -sum(coeffs[i-k]*traces[k] for k in range(1,i+1))
        assert z%i == 0
        coeffs.append(z//i)
    zeros = 0
    while not coeffs[-1]:
        zeros += 1
        coeffs.pop()
    def changes(sign):
        c = [x*sign**i for i,x in enumerate(coeffs) if x]
        return sum(x*y < 0 for x,y in zip(c,c[1:]))
    pos, neg = changes(1), changes(-1)
    # Descartes gives upper bounds for both counts. Their sum attains
    # the degree after zeros are removed because all roots are real.
    assert pos+neg+zeros == n
    return pos,neg,zeros


def eliminate(g,h):
    """Exact variable elimination with an integer table for each separator."""
    n,edges = g
    spins = range(len(h))
    edge = {(i,j):h[i][j] for i,j in product(spins,repeat=2)}
    factors = [(uv,edge) for uv in edges]
    remaining = set(range(n))
    constant = 1
    while remaining:
        def around(v):
            return set().union(*(set(scope) for scope,_ in factors if v in scope))-{v}
        v = min(remaining,key=lambda u:(len(around(u)),u))
        nb = tuple(sorted(around(v)))
        idx = {w:i for i,w in enumerate((v,)+nb)}
        incident = [(tuple(idx[u] for u in scope),table)
                    for scope,table in factors if v in scope]
        factors = [(s,t) for s,t in factors if v not in s]
        table = {}
        for values in product(spins,repeat=len(nb)):
            total = 0
            for spin in spins:
                row = (spin,)+values
                total += prod(t[tuple(row[i] for i in pos)] for pos,t in incident)
            table[values] = total
        if nb:
            factors.append((nb,table))
        else:
            constant *= table[()]
        remaining.remove(v)
    assert not factors
    return constant


def relation(a,b):
    return '<' if a<b else '=' if a==b else '>'


def triangles(g):
    n, edges = g
    return [set(t) for t in combinations(range(n),3)
            if all(e in edges for e in combinations(t,2))]


def pair_types(g):
    ts = triangles(g)
    return {sum(len({a,b}&s) == len({a,b}&t) == 1 for a,b in g[1])-1
            for s,t in combinations(ts,2) if not s&t}


def main():
    if not __debug__:
        raise SystemExit('Run without -O to enable the checks.')
    graphs, matrices = examples(), models()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--graph',choices=graphs)
    parser.add_argument('--model',choices=matrices)
    parser.add_argument('--values',action='store_true',help='print the complete integer triples')
    args = parser.parse_args()
    for k in range(3):
        assert k in pair_types(graphs[f'k{k}'])
    # Removing the inertia assumption really can change the sign.
    wrong = [[101,100],[100,101]]
    assert inertia(wrong) == char_inertia(wrong) == (2,0,0)
    assert brute(*graphs['K4'],wrong)**6 > brute(*graphs['K33'],wrong)**4
    print('Negative control with two positive eigenvalues gives strict reversal on K4')
    print('model graph vertices triangles cubic-relation cover-relation')
    counts = Counter()
    for name,h in matrices.items():
        if args.model and args.model != name:
            continue
        sig = inertia(h)
        assert sig == char_inertia(h) and sig[0] == 1 and min(map(min,h)) >= 0
        k = biclique(3,3,h)
        assert k == brute(*graphs['K33'],h) == eliminate(graphs['K33'],h)
        print(name,'inertia (+,-,0)',sig,'K33',k)
        for label,g in graphs.items():
            if args.graph and args.graph != label:
                continue
            n,edges = g
            tri = len(triangles(g))
            z = eliminate(g,h)
            if n<=6 or len(h)**n<=70000:
                assert z == brute(n,edges,h)
            z2 = eliminate(cover(g),h)
            c = relation(z**6,k**n)
            d = relation(z**2,z2)
            assert c != '>' and z2**3 <= k**n
            if sig[1] and tri:
                assert c == '<'
            if not sig[1] or label == 'K33':
                assert c == '='
            counts[c,d] += 1
            print(name,label,n,tri,c,d,flush=True)
            if args.values:
                print('Z, K, Zcover',z,k,z2)
    print('PASS',sum(counts.values()),'comparisons',sorted(counts.items()))


if __name__ == '__main__':
    main()
