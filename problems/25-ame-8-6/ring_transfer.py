"""Exact graph-cut counts, transfer controls and two-copy tests for a tensor ring."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod


def connected(size, edges):
    reached = {0}
    for _ in range(size):
        for a,b in edges:
            if a in reached or b in reached:
                reached.update((a,b))
    return len(reached) == size


def directed_counts(size, edges):
    """Internal in-degree vectors with a compatible acyclic orientation."""
    for flips in product((0,1),repeat=len(edges)):
        incoming = [0]*size
        exits = [[] for _ in range(size)]
        for edge,flip in zip(edges,flips):
            source,target = edge if not flip else edge[::-1]
            incoming[target] += 1
            exits[source].append(target)
        vector = tuple(incoming)
        pending = [i for i in range(size) if not incoming[i]]
        for i in pending:
            for j in exits[i]:
                incoming[j] -= 1
                if not incoming[j]:
                    pending.append(j)
        if len(pending)==size:
            yield vector


def graph_counts(size, edges):
    physical = [4-sum((i==a)+(i==b) for a,b in edges) for i in range(size)]
    assert sum(physical)==8 and min(physical)>=0
    leaves = [i for i,count in enumerate(physical) for _ in range(count)]
    directed = set(directed_counts(size,edges))
    widths = {mask:sum(((mask>>a)^(mask>>b))&1 for a,b in edges) for mask in range(1<<size)}
    acyclic = bottlenecks = 0
    for sites in combinations(range(1,8),3):
        kept = Counter(leaves[i] for i in (0,*sites))
        required = tuple(kept[i]+2-physical[i] for i in range(size))
        acyclic += required in directed
        minimum = min(width + sum(physical[i]-kept[i] if (mask>>i)&1 else kept[i]
                                  for i in range(size))
                      for mask,width in widths.items())
        bottlenecks += minimum<4
    return acyclic,bottlenecks


def four_vertex_counts():
    result = Counter()
    for edges in combinations_with_replacement(combinations(range(4),2),4):
        if connected(4,edges):
            result[graph_counts(4,edges)] += 1
    return result


def six_vertex_counts():
    results = {}
    for edges in combinations(combinations(range(6),2),8):
        degrees = tuple(sum(i in e for e in edges) for i in range(6))
        if degrees!=tuple(sorted(degrees)) or max(degrees)>4 or not connected(6,edges):
            continue
        groups = [tuple(i for i,d in enumerate(degrees) if d==degree) for degree in range(1,5)]
        relabelings = (sum(placement,()) for placement in product(*(permutations(g) for g in groups)))
        if any(tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in edges)) < edges
               for p in relabelings):
            continue
        results[edges] = graph_counts(6,edges)
    return results


def two_copy_control(d):
    bad = {15,60,195,240}
    p = [Q(1,d**(2 if mask in bad else min(mask.bit_count(),8-mask.bit_count())))
         for mask in range(256)]
    swap = [sum((-1)**(s&v).bit_count()*value for s,value in enumerate(p))
            for v in range(256)]
    ppt = [sum((-1)**(s&~v).bit_count()*d**(8-s.bit_count())*value
               for s,value in enumerate(p) if s&v==v)
           for v in range(256)]
    return min(swap),min(ppt)


def field_control(p, final_ratio):
    ratios = [(1,-1)]*3 + [(final_ratio,-final_ratio)]
    return sum((prod(choice)-1)%p != 0 for choice in product(*ratios)) // 2


if __name__ == '__main__':
    print('four vertices, labeled loop-free graphs by (acyclic cuts, bottlenecks):',
          dict(sorted(four_vertex_counts().items())))
    graphs = six_vertex_counts()
    print('six vertices, simple graphs by (acyclic cuts, bottlenecks):',
          dict(sorted(Counter(graphs.values()).items())))
    best = max(graphs.values(),key=lambda row:(row[0],-row[1]))
    print('largest acyclic count:', best, next(g for g,v in graphs.items() if v==best))
    assert field_control(5, 2) == 8
    assert field_control(3, 1) == 4
    assert two_copy_control(6) == (0,0)
    print('field-five positive control and dimension-six two-copy test passed')
