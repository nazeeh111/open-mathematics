"""Realize the vertices of a correlation-polytope face on a linear-width map."""

import argparse
from collections import Counter
from itertools import combinations, permutations, product
from typing import NamedTuple

from universal_order import assignment, construct_lanes, verify_stack


HALF_SWEEP = 8


class CorrelationFold(NamedTuple):
    width: int
    labels: str
    stack: tuple[int, ...]
    marks: tuple[int, ...]  # Face IDs in increasing mark-label order.


def construct(bits):
    """Return a full fold whose marked comparisons encode bits and pair products."""
    bits = tuple(bits)
    if not bits or any(bit not in (0, 1) for bit in bits):
        raise ValueError('expected a nonempty binary word')
    targets = []
    for bit in reversed(bits):
        # Physical mark labels are 2k, ..., 1, so the even mark comes first.
        targets.extend((6, 2) if bit else (4, 4))
    stack, physical_marks = construct_lanes(targets, HALF_SWEEP)
    width, labels = assignment(len(targets), half=HALF_SWEEP)
    return CorrelationFold(width, labels, stack, physical_marks[::-1])


def check(bits, fold=None):
    """Verify the stack, the projected order, and Maksimenko's face equations."""
    bits = tuple(bits)
    if fold is None:
        fold = construct(bits)
    k = len(bits)
    assert fold.width == 32*k-15
    rank = verify_stack(fold.width, fold.labels, fold.stack)
    marked_rank = (None,) + tuple(rank[cell] for cell in fold.marks)
    actual = tuple(sorted(range(1, 2*k+1), key=marked_rank.__getitem__))
    descending = range(2*k, 0, -1)
    expected = (
        tuple(m for m in descending if bits[(m-1)//2] and m % 2)
        + tuple(m for m in descending if not bits[(m-1)//2])
        + tuple(m for m in descending if bits[(m-1)//2] and not m % 2)
    )
    assert actual == expected

    def y(a, b):
        return int(marked_rank[a] < marked_rank[b])

    diagonal = tuple(y(2*i-1, 2*i) for i in range(1, k+1))
    assert diagonal == bits
    # Face equations (9)–(11) and product map of arXiv:1704.06170.
    for i, j in combinations(range(1, k+1), 2):
        assert y(2*i, 2*j-1) == 0
        assert diagonal[i-1] + y(2*i, 2*j) == y(2*i-1, 2*j)
        assert y(2*i-1, 2*j-1) + diagonal[j-1] == y(2*i-1, 2*j)
        assert diagonal[j-1] - y(2*i, 2*j) == bits[i-1] * bits[j-1]
    return actual


def independent_set_weights(k, edges):
    """Return integer coefficients on labeled mark comparisons for Independent Set."""
    edges = tuple(edges)
    if any(not 1 <= i < j <= k for i, j in edges) or len(set(edges)) != len(edges):
        raise ValueError("expected distinct undirected edges with 1 <= i < j <= k")
    penalty = k + (k+1)*len(edges) + 1
    weights = Counter({(2*i-1, 2*i): 1 for i in range(1,k+1)})
    for i, j in edges:
        weights[2*j-1, 2*j] -= k+1
        weights[2*i, 2*j] += k+1
    for i, j in combinations(range(1,k+1), 2):
        oi, ei, oj, ej = 2*i-1, 2*i, 2*j-1, 2*j
        for key in ((ei,oj), (oi,ei), (ei,ej), (oi,oj), (oj,ej)):
            weights[key] -= penalty
        weights[oi,ej] += 2*penalty
    return {pair: w for pair,w in weights.items() if w}


def check_score():
    k = 3
    possible_edges = tuple(combinations(range(1,k+1),2))
    for mask in product((0,1), repeat=len(possible_edges)):
        edges = [e for e, active in zip(possible_edges,mask) if active]
        weights = independent_set_weights(k, edges)
        def score(order):
            rank = {a:i for i,a in enumerate(order)}
            return sum(w for (a,b),w in weights.items() if rank[a] < rank[b])
        best = max(sum(bits) for bits in product((0,1), repeat=k)
                   if all(not (bits[i-1] and bits[j-1]) for i,j in edges))
        # All permutations give an upper bound; actual constructed folds attain it.
        assert max(score(order) for order in permutations(range(1,2*k+1))) == best
        assert max(score(check(bits)) for bits in product((0,1),repeat=k)) == best
    print("Independent Set score verified on every graph on three vertices.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('word', nargs='?', help='binary word specifying a correlation vertex')
    parser.add_argument('--check-through', type=int, help='check all binary words up to this length')
    args = parser.parse_args()
    if not __debug__:
        parser.error('verification requires Python assertions')
    if args.check_through is not None and args.word is None and args.check_through > 0:
        for k in range(1, args.check_through + 1):
            fixture = assignment(2*k, half=HALF_SWEEP)
            for bits in product((0, 1), repeat=k):
                fold = construct(bits)
                assert (fold.width, fold.labels) == fixture
                check(bits, fold)
            print(f'k={k}, width={fixture[0]}, verified all {2**k} binary words')
        check_score()
    elif args.word and set(args.word) <= {'0', '1'} and args.check_through is None:
        bits = tuple(map(int, args.word))
        fold = construct(bits)
        marked_order = check(bits, fold)
        print('columns', fold.width)
        print('MV labels', fold.labels)
        print('marked cell IDs in label order', *fold.marks)
        print('mark order', *marked_order)
        print('full layer order', *fold.stack)
    else:
        parser.error('provide a binary word or a positive --check-through bound')


if __name__ == '__main__':
    main()
