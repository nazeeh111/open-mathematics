"""Periodic witnesses for an arbitrarily long chain of ternary copy blocks."""
import argparse
from itertools import combinations, product
from betweenness import directed_edges, orders
from strip_join import hinges

# Band direction followed by its slot order. A star delays a slot by one block.
TEMPLATES = (
    ((1, 'A1 A3'), (-1, 'C5 B3 C1 B1'), (1, 'B0 C0 B2 C2 C3 C4 B4 B5'),
     (-1, 'A5 A4 A2 A0')),
    ((-1, 'A3 C5 B3 A1 C1 B1'), (1, 'B0 C0 A0 A5* A4* B2 C2 C3 C4 A2 B4 B5')),
    ((-1, 'C5 A3 B3 C1 A1 B1'), (1, 'B0 A0 A5* A4* C0 B2 A2 C2 C3 C4 B4 B5')),
)


def cell(n, j, token):
    return 'ABC'.index(token[0])*n + 6*j + int(token[1])


def edges(k):
    n = 6*k-1
    for j in range(k):
        def embed(v):
            r,c = divmod(v,5)
            return r*n+6*j+c
        for a,b in directed_edges():
            yield embed(a),embed(b)
        if j+1 == k:
            continue
        # The ordered endpoints encode the eight directed hinges at each spacer.
        for a,b in [('A5','A4'), ('A6','A5'), ('B5','A5'), ('B4','B5'),
                    ('B5','B6'), ('C5','B5'), ('C5','C4'), ('C5','C6')]:
            yield cell(n,j,a),cell(n,j,b)


def stack(k, state):
    n = 6*k-1
    keyed = []
    for j in range(k):
        for band,(sign,words) in enumerate(TEMPLATES[state]):
            for slot,token in enumerate(words.split()):
                if token[1]=='5' and j==k-1:
                    continue
                key = (band,sign*(j+int(token.endswith('*'))),slot)
                keyed.append((key,cell(n,j,token)))
    assert len({key for key,_ in keyed})==3*n
    return tuple(v for _,v in sorted(keyed))


def local(order, n, j):
    return tuple(5*(v//n)+v%n-6*j for v in order if 0<=v%n-6*j<5)


def check(k, state):
    n = 6*k-1
    directed = set(edges(k))
    sides = {(a,b):s for a,b,s in hinges(3,n)}
    assert {tuple(sorted(e)) for e in directed}==sides.keys()
    assert len(directed)==len(sides)
    order = stack(k,state)
    assert sorted(order)==list(range(3*n))
    rank = {v:i for i,v in enumerate(order)}
    assert all(rank[a] < rank[b] for a,b in directed)
    for (a,b),(c,d) in combinations(directed,2):
        if sides[tuple(sorted((a,b)))]==sides[tuple(sorted((c,d)))]:
            assert not (rank[a]<rank[c]<rank[b]<rank[d] or rank[c]<rank[a]<rank[d]<rank[b])
    assert all(local(order,n,j)==stack(1,state) for j in range(k))
    if k >= 2:
        for a,b in zip(order,order[1:]):
            assert any(0 <= a%n-6*j < 11 and 0 <= b%n-6*j < 11 for j in range(k-1))


def check_interface():
    local_states = [stack(1,s) for s in range(3)]
    assert len(set(local_states))==3
    assert set(orders(5,edges(1)))==set(local_states)
    relation = []
    for first,second in product(local_states,repeat=2):
        comparisons = list(edges(2))
        for j,seq in enumerate((first,second)):
            block = [11*(v//5)+v%5+6*j for v in seq]
            comparisons.extend(zip(block,block[1:]))
        for order in orders(11,comparisons):
            relation.append(tuple(local_states.index(local(order,11,j)) for j in (0,1)))
    assert sorted(relation)==[(0,0),(1,1),(2,2)]
    print('Two blocks: three full orders, one per diagonal state pair.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', nargs=2, type=int, metavar=('BLOCKS','STATE'))
    args=parser.parse_args()
    if args.emit:
        k,s=args.emit
        if k<1 or s not in range(3):
            parser.error('the number of blocks must be positive and the state must be 0, 1 or 2')
        check(k,s)
        print(*stack(k,s))
    else:
        check_interface()
        for k,s in product(range(1,9),range(3)):
            check(k,s)
        print('Three templates verified through eight blocks, including consecutive-pair coverage.')
