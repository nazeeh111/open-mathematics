"""Compare port-based merging and MV-only recognition with full stack enumeration."""

from collections import defaultdict
from itertools import product
from math import comb

from closure import problem
from gap_runs import extensions, merge, solve
from longitudinal_code import valid_order
from strip_join import hinges, orders


def check(n):
    edges = list(hinges(3,n))
    projections = set()
    labels = set()
    for full in orders(3,n):
        projections.add((tuple(v for v in full if v<2*n),
                         tuple(v for v in full if v>=n)))
        if n <= 3:
            rank = {v:i for i,v in enumerate(full)}
            labels.add(''.join(str(int(rank[a]>rank[b]) ^ (sum(divmod(a,n))%2))
                               for a,b,_ in edges))
    left, right = defaultdict(list), defaultdict(list)
    for order in orders(2,n):
        left[tuple(v for v in order if v>=n)].append(order)
        lower = tuple(v+n for v in order)
        right[tuple(v for v in lower if v<2*n)].append(lower)
    total = yes = 0
    for key, group in left.items():
        for u,v in product(group,right[key]):
            full = merge(n,u,v)
            assert (full is not None) == ((u,v) in projections)
            if full is not None:
                assert tuple(x for x in full if x<2*n) == u
                assert tuple(x for x in full if x>=n) == v
                rank = {x:i for i,x in enumerate(full)}
                directed = [(a,b,p) if rank[a]<rank[b] else (b,a,p) for a,b,p in edges]
                assert valid_order(full,directed)
                yes += 1
            total += 1
    print(f"Width {n}: {yes} merging and {total-yes} nonmerging prescribed pairs.",flush=True)
    if n <= 3:
        for bits in product('01',repeat=5*n-3):
            word = ''.join(bits)
            full = solve(n,word)
            assert (full is not None) == (word in labels)
            if full is not None:
                assert valid_order(full,problem(n,word)[0])
        print(f"Checked all {2**(5*n-3)} raw assignments; {len(labels)} fold.",flush=True)


def longer_checks():
    n = 6
    upper = (0,5,11,10,4,3,9,8,2,1,7,6)
    lower = (12,17,11,10,16,15,9,8,14,13,7,6)
    # Three pairs of gaps joined by bridges on page zero form a triangle.
    def bridges(order, outer):
        gap = {}
        count = 0
        for cell in order:
            if n <= cell < 2*n:
                count += 1
            else:
                gap[cell] = count
        return {tuple(sorted((gap[outer+j],gap[outer+j+1]))) for j in range(0,n-1,2)}
    assert bridges(upper,0) & bridges(lower,2*n) == {(0,2),(0,4),(2,4)}
    full = merge(n,upper,lower)
    assert full is not None
    assert tuple(x for x in full if x<2*n) == upper
    assert tuple(x for x in full if x>=n) == lower

    for n in range(3,13):
        def forward(a, page):
            row,col = divmod(a,n)
            if page < 2:
                return row != 1 and col != n-2
            return (row == 0) == (col != n-1)
        labels = ''.join(str(int(not forward(a,p)) ^ (sum(divmod(a,n)) % 2))
                         for a,b,p in hinges(3,n))
        arcs, _ = problem(n,labels)
        for start in (0,n):
            cells = range(start,start+2*n)
            edges = [e for e in arcs if e[0] in cells and e[1] in cells]
            assert sum(1 for _ in extensions(cells,edges)) == comb(n,2)
        stack = solve(n,labels)
        assert stack is not None and valid_order(stack,arcs)
    print("Verified a cyclic gap interaction and quadratic strip counts through width 12.")


if __name__ == '__main__':
    for width in range(1,5):
        check(width)
    longer_checks()
