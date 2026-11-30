"""Merge two valid, prescribed strip orders using cuts and balanced separators."""
from collections import defaultdict, deque
from itertools import combinations, product
from math import isqrt

from strip_join import hinges, orders


def components(nodes, graph):
    unseen = set(nodes)
    result = []
    while unseen:
        start = unseen.pop()
        part = {start}
        todo = [start]
        while todo:
            v = todo.pop()
            for w in graph[v]:
                if w in unseen:
                    unseen.remove(w)
                    part.add(w)
                    todo.append(w)
        result.append(part)
    return result


def decompose(nodes, graph):
    """Exhaust small separators; this simple choice needs no planar embedding API."""
    if not nodes:
        return None
    vertices = sorted(nodes, key=lambda v: (-len(graph[v] & nodes), v))
    m = len(vertices)
    for count in range(min(m, isqrt(8*m))+1):
        for separator in combinations(vertices,count):
            parts = components(nodes.difference(separator),graph)
            if all(3*len(part) <= 2*m for part in parts):
                return separator, [decompose(part,graph) for part in parts]
    raise AssertionError('planar separator bound violated')


def check_order(order, vertices, edges):
    if sorted(order) != list(vertices):
        raise ValueError('strip order must list every strip cell exactly once')
    rank = {v:i for i,v in enumerate(order)}
    pages = defaultdict(list)
    for a,b,s in edges:
        if a in rank and b in rank:
            lo,hi = sorted((rank[a],rank[b]))
            if any((lo<x<hi) != (lo<y<hi) for x,y in pages[s]):
                raise ValueError('strip contains a crossing')
            pages[s].append((lo,hi))


def prune_domains(domains, graph, compatible):
    """Enforce arc consistency in place. Every solution survives each deletion."""
    pending = deque((v,w) for v in domains for w in graph[v])
    while pending:
        v,w = pending.popleft()
        supported = [x for x in domains[v] if any(compatible(v,x,w,y) for y in domains[w])]
        if len(supported) == len(domains[v]):
            continue
        domains[v] = supported
        if not supported:
            return False
        pending.extend((u,v) for u in graph[v] if u != w)
    return True


def cut_constraints(n, upper, lower):
    """Build the binary cut problem, or return None for disagreeing middle orders."""
    if n < 1:
        raise ValueError('expected a positive column count')
    edges = list(hinges(3,n))
    check_order(upper,range(2*n),edges)
    check_order(lower,range(n,3*n),edges)
    middle = [v for v in upper if v>=n]
    if middle != [v for v in lower if v<2*n]:
        return None
    rank = {v:i for i,v in enumerate(upper)}
    faces = [[0]*(2*n+1) for _ in range(2)]
    for e,(a,b,side) in enumerate(edges):
        if side < 2 and a in rank and b in rank:
            lo,hi = sorted((rank[a],rank[b]))
            for cut in range(lo+1,hi+1):
                faces[side][cut] |= 1<<e

    domains = {}
    chain = []
    g = 0
    for v in lower:
        if v<2*n:
            g += 1
            continue
        j = v-2*n
        first = rank[middle[g-1]]+1 if g else 0
        last = rank[middle[g]] if g<n else 2*n
        domains[j] = range(first,last+1)
        chain.append(j)

    # Each graph edge has one or both of the two binary tests.
    chain_edges = set(zip(chain,chain[1:]))
    graph = [set() for _ in range(n)]
    for a,b in list(chain_edges)+[(j,j+1) for j in range(n-1)]:
        graph[a].add(b)
        graph[b].add(a)

    def compatible(v,cv,w,cw):
        if (v,w) in chain_edges and cv>cw:
            return False
        if (w,v) in chain_edges and cw>cv:
            return False
        if abs(v-w)==1:
            face = faces[min(v,w)%2]
            return face[cv] == face[cw]
        return True

    return domains, chain, graph, compatible


def merge(n, upper, lower):
    """Input cells are zero-based row-major IDs; orders list layers bottom to top."""
    constraints = cut_constraints(n,upper,lower)
    if constraints is None:
        return None
    domains,chain,graph,compatible = constraints

    def solve(tree,boundary):
        sep,children = tree
        for choice in product(*(domains[v] for v in sep)):
            fixed = dict(boundary)
            for v,cut in zip(sep,choice):
                if any(not compatible(v,cut,w,fixed[w]) for w in graph[v] if w in fixed):
                    break
                fixed[v] = cut
            else:
                result = dict(zip(sep,choice))
                for child in children:
                    extension = solve(child,fixed)
                    if extension is None:
                        break
                    result.update(extension)
                else:
                    return result
        return None

    if not prune_domains(domains,graph,compatible):
        return None
    cuts = solve(decompose(set(range(n)),graph),{})
    if cuts is None:
        return None
    inserts = [[] for _ in range(2*n+1)]
    for j in chain:
        inserts[cuts[j]].append(j+2*n)
    out = []
    for i,bucket in enumerate(inserts):
        out.extend(bucket)
        if i<len(upper):
            out.append(upper[i])
    return tuple(out)


def census(n):
    full = set(orders(3,n))
    projections = {(tuple(v for v in o if v<2*n),tuple(v for v in o if v>=n))
                   for o in full}
    by_middle = defaultdict(list)
    strips = list(orders(2,n))
    for o in strips:
        lower = tuple(v+n for v in o)
        by_middle[tuple(v for v in lower if v<2*n)].append(lower)
    yes = no = 0
    for upper in strips:
        for lower in by_middle[tuple(v for v in upper if v>=n)]:
            result = merge(n,upper,lower)
            assert (result is not None) == ((upper,lower) in projections)
            if result is None:
                no += 1
            else:
                assert result in full
                assert tuple(v for v in result if v<2*n)==upper
                assert tuple(v for v in result if v>=n)==lower
                yes += 1
    print(f'{n} columns: {yes} compatible pairs merge, {no} fail',flush=True)


if __name__=='__main__':
    import sys
    for arg in sys.argv[1:] or (1,2,3,4):
        census(int(arg))
