#!/usr/bin/env python3
"""Assemble the order-19 exceptions. Input is the small graph6 catalogue."""
from itertools import permutations, combinations, product
from functools import lru_cache
from pathlib import Path
import sys


def parse(row):
    n = row[0] - 63
    edges = []
    for j in range(n):
        for i in range(j):
            bit = j*(j-1)//2+i
            if (row[1 + bit//6]-63) & (32 >> (bit % 6)):
                edges.append((i, j))
    return n, tuple(edges)


def encode(edges):
    adj = [0]*19
    data = bytearray([82]+[63]*29)
    for i, j in edges:
        if i > j:
            i,j = j,i
        if i == j or adj[j] >> i & 1 or (i and adj[i] & adj[j] & ~1):
            return None
        adj[j] |= 1 << i
        adj[i] |= 1 << j
        k = j*(j-1)//2+i
        data[1+k//6] += 32 >> (k % 6)
    assert all(s.bit_count()==4 for s in adj)
    return bytes(data)


@lru_cache(None)
def assignments(core, offset, needs, cross):
    n, edges = core
    inside = tuple((offset+i,offset+j) for i,j in edges)
    slots = tuple(x for x,d in needs for _ in range(d))
    degrees = [0]*n
    for i,j in edges:
        degrees[i] += 1
        degrees[j] += 1
    terminals = tuple(offset+i for i,d in enumerate(degrees) for _ in range(4-d))
    assert len(slots)+cross == len(terminals)
    found = []
    for order in sorted(set(permutations(terminals))):
        if any(slots[i]==slots[i-1] and order[i]<=order[i-1] for i in range(1,len(slots))):
            continue
        if any(x and (order[i-1],order[i]) in inside
               for i,x in enumerate(slots) if i and x==slots[i-1]):
            continue
        out = inside+tuple(zip(slots,order))
        found.append((out,order[len(slots):]))
    return found


def templates(k):
    # Output the old edges on F and the required neighbour multiplicities
    # on both shores. In the last case two edges directly join the shores.
    triangle = ((0,1),(0,2),(1,2))
    if k==1:
        for v in range(3):
            yield triangle, {i:2 for i in range(5) if i!=v}, {v:2,3:2,4:2}
        return
    two = triangle+((0,3),(0,4),(3,4))
    if k==5:
        for ring in ((5,6,7,8),(1,5,6,7),(1,3,5,6),(1,5,3,6)):
            shape = two+tuple(zip(ring,ring[1:]+ring[:1]))
            meet = set(ring) & set(range(1,5))
            both = set(range(5,9)) - set(ring)
            free = set(range(1,9))-meet-both
            for choice in combinations(sorted(free),4-len(both)):
                yield shape, {i:2 for i in both|set(choice)}, {i:2 for i in both|(free-set(choice))}
        return
    for pair in combinations(range(1,5),2):
        left = {i:2 for i in pair}
        right = {i:2 for i in range(1,5) if i not in pair}
        if k==4:
            yield two, left, right
            continue
        for v in (5,6):
            left[v]=right[v]=2
        if k==2:
            yield two, left, right
        else:
            for u,v in combinations(sorted(right),2):
                if (u,v) in two:
                    continue
                final = {x:(1 if x in (u,v) else 2) for x in right}
                yield two+((u,v),), left, final


def assemble(cores, k):
    m, n, cross = [(6,15,0),(6,10,0),(6,11,0),(11,11,2),(6,6,0)][k-1]
    f = [5,7,7,5,9][k-1]
    seen = set()
    for old, left, right in templates(k):
        for a,b in product(cores[m],cores[n]):
            x = assignments(a,f,tuple(sorted(left.items())),cross)
            y = assignments(b,f+a[0],tuple(sorted(right.items())),cross)
            for (aa,at),(bb,bt) in product(x,y):
                code = encode(old+aa+bb+tuple(zip(at,bt)))
                if code:
                    seen.add(code)
    return sorted(seen)


if __name__ == "__main__":
    classes = {m:[] for m in (6,10,11,15)}
    for row in Path(sys.argv[1]).read_bytes().splitlines():
        g = parse(row)
        classes[len(g[1])].append(g)
    for k in ([int(sys.argv[2])] if len(sys.argv)==3 else range(1,6)):
        for code in assemble(classes,k):
            sys.stdout.buffer.write(code+b'\n')
