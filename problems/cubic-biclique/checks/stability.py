#!/usr/bin/env python3
"""Finite checks of the stability proof, using integers and rational intervals."""
import argparse
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from irregular import biclique, check_graph, inertia
from regular import char_inertia, eliminate, examples, graph, models, triangles


def labelled(n):
    """Choose all edges to larger labels once, in order of their smaller end."""
    rem, edges = [3] * n, []

    def generate(v):
        if v == n:
            yield n, tuple(edges)
            return
        options = [i for i in range(v+1, n) if rem[i]]
        for tail in combinations(options, rem[v]):
            for i in tail:
                rem[i] -= 1
                edges.append((v,i))
            if all(rem[i] <= n-v-2 for i in range(v+1,n)):
                yield from generate(v+1)
            for i in tail:
                rem[i] += 1
                edges.pop()
    yield from generate(0)


def ball(adj, seeds, r):
    seen = set(seeds)
    for _ in range(r):
        larger = seen.union(*(adj[i] for i in seen))
        if seen == larger:
            break
        seen = larger
    return seen


def audit_graph(g):
    n, edges = g
    assert check_graph(n,edges) == (3,)*n
    adj = [set() for _ in range(n)]
    for a,b in edges:
        adj[a].add(b)
        adj[b].add(a)
    # Identify the extremal components without the local selection criterion.
    remaining, bad = set(range(n)), set()
    while remaining:
        r = min(remaining)
        comp = ball(adj,{r},n)
        assert comp <= remaining
        remaining -= comp
        if len(comp) != 6 or any(adj[i] != adj[r] for i in comp-adj[r]):
            bad.update(comp)
    tri = triangles(g)
    near = ball(adj,set().union(*tri),4)
    assert len(near) <= 138*len(tri)
    packed, covered, switches = [], set(), 0
    for w in sorted(bad-near):
        A = adj[w]
        def paths(t):
            return [(v,z) for v in sorted(adj[t]-A) for z in sorted(adj[v]-A-{t})]
        options = [t for t in sorted(ball(adj,{w},2)-A-{w}) if adj[t] != A]
        assert options
        # Try every possible first choice, including the exceptional j=1 case.
        for initial in options:
            t = initial
            if not paths(t):
                assert len(A & adj[t]) == 1
                switches += 1
                for other in adj[t]-A:
                    assert len(A & adj[other]) == 2 and paths(other)
                t = min(adj[t]-A)
            v,z = paths(t)[0]
            assert t not in A and {v,z}.isdisjoint(A) and len(A & adj[t]) in (1,2)
            for u in A & adj[t]:
                a, = adj[u]-{w,t}
                assert a not in A | adj[t] and z not in adj[t]
        if w not in covered:
            packed.append((w,t))
            here = ball(adj,{w,t},5)
            assert len(here) <= 188
            covered.update(here)
    assert bad <= covered | near
    assert len(bad) <= 138*len(tri)+188*len(packed)
    touched = set()
    for w,t in packed:
        assert ball(adj,{w,t},2) <= ball(adj,{w},4)
        assert ball(adj,{w},4).isdisjoint(touched)
        touched.update(ball(adj,{w,t},1))
    return len(bad),len(packed),switches


def additional_graphs():
    # In each copy subdivide one edge of K(3,3), then join the two new vertices.
    link = [(i,j) for i in range(3) for j in range(3,6) if (i,j) != (0,3)]
    link.extend([(0,6),(3,6)])
    bridge = graph(14,link+[(i+7,j+7) for i,j in link]+[(6,13)])
    prism = graph(40,[(i+s,(i+1)%20+s) for i in range(20) for s in (0,20)]
                    + [(i,i+20) for i in range(20)])
    cube = examples()['cube']
    mixed = graph(18,list(cube[1])+[(a+8,b+8) for a,b in examples()['disjoint'][1]])
    return {'switch':bridge, 'prism':prism, 'mixture':mixed}


def root_interval(x, n, scale=10**108):
    """Rational enclosure by binary search, including both endpoints."""
    assert 0 <= x <= 2
    y = x * scale**n // 1
    a,b = 0,2*scale+1
    while a+1 < b:
        m = (a+b)//2
        if m**n <= y:
            a = m
        else:
            b = m
    lo,hi = Q(a,scale),Q(b,scale)
    assert lo**n <= x < hi**n
    return lo,hi


def pair_law(h):
    """The counting-measure joint law of two same-side colours in K(3,3).

    On normalization each entry U_H(x,y) is c^9 mu_x mu_y U_W(x,y).
    Computing U_H directly skips algebraic normalization constants.
    """
    S = range(len(h))
    triples = list(product(S,repeat=3))
    f = [[prod(h[x][i] for i in t) for t in triples] for x in S]
    weights = [sum(row) for row in zip(*f)]
    u = [[sum(sum(h[x][i]*h[y][i]*h[z][i] for i in S)**3 for z in S)
          for y in S] for x in S]
    for x,y in product(S,repeat=2):
        assert u[x][y] == sum(a*b*w for a,b,w in zip(f[x],f[y],weights))
    sums = list(map(sum,u))
    K = sum(sums)
    assert K == biclique(3,3,h) == eliminate(examples()['K33'],h) and K > 0
    active = [x for x in S if any(h[x])]
    assert active == [x for x in S if sums[x] > 0]
    equal = all(K*u[x][y] == sums[x]*sums[y] for x,y in product(S,repeat=2))
    lo,hi = Q(0),Q(0)
    for x in active:
        b = Q(sums[x],K)
        assert u[x][x] > 0
        parts = [root_interval(Q(u[x][y]*sums[y],sums[x]*K),2) for y in active]
        l,r = map(sum,zip(*parts))
        lo += b * root_interval(l,3)[0]
        hi += b * root_interval(r,3)[1]
    assert 0 < lo <= hi and hi-lo < Q(1,10**96)
    return K,equal,lo,hi


def main():
    if not __debug__:
        raise SystemExit('Run without -O to enable the checks.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--model',choices=models(),help='rerun one matrix, skipping enumeration')
    args = parser.parse_args()
    for n,expected in ([] if args.model else [(0,1),(4,1),(6,70),(8,19355)]):
        count = clean = 0
        for g in labelled(n):
            _,k,_ = audit_graph(g)
            count += 1
            clean += k > 0
        assert count == expected
        print(f'n={n} labelled cubic graphs={count} with a selected pair={clean}')
    samples = examples() | additional_graphs()
    stats = {name:audit_graph(g) for name,g in samples.items()}
    assert stats['switch'][2] > 0 and stats['prism'][1] >= 3
    for tag in additional_graphs():
        print(tag, 'outside K33, pairs, replacements', *stats[tag])
    print('model floor(10^18 rho) e with 2^(-e-1) < 1-rho < 2^(-e) comparisons')
    for name,h in models().items():
        if args.model and name != args.model:
            continue
        sig = inertia(h)
        assert sig == char_inertia(h) and sig[0] == 1
        K,equal,lo,hi = pair_law(h)
        assert equal == (sig[1] == 0)
        if equal:
            assert lo <= 1 <= hi
            lo = hi = Q(1)
            e = 'equal'
        else:
            assert hi < 1
            e = 0
            while (1-hi)*2**(e+1) <= 1:
                e += 1
            assert (1-lo)*2**e < 1
        assert lo*10**18//1 == hi*10**18//1
        count = 0
        for tag,g in samples.items():
            outside,m,_ = stats[tag]
            # Discard the triangle factor and use the lower endpoint for rho.
            z = eliminate(g,h)
            assert z**6 <= lo**(6*m) * K**g[0]
            assert (z**6 == K**g[0]) == (equal or outside == 0)
            count += 1
        print(name, lo*10**18//1, e, count)


if __name__ == '__main__':
    main()
