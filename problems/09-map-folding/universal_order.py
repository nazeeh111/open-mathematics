"""Construct a fixed-MV three-row map and realize a chosen order of its marks."""
import argparse
from itertools import permutations
from math import factorial

from closure import maekawa
from strip_join import hinges


def construct(order):
    """Marks 1..k are in physical column order; argument is their bottom-to-top order."""
    k = len(order)
    if k < 1 or sorted(order) != list(range(1,k+1)):
        raise ValueError('expected a permutation of 1..k')
    half = 2*k+2
    targets = [0]*k
    for rank, label in enumerate(order, 1):
        targets[label-1] = 2*rank
    return construct_lanes(targets, half)


def construct_lanes(targets, half):
    """Place successive physical marks on specified even lanes, allowing repeats."""
    k = len(targets)
    if not isinstance(half, int) or half < 2 or half % 2:
        raise ValueError('expected an even sweep half-length of at least two')
    if k < 1 or any(not isinstance(lane, int) or lane % 2 or not 2 <= lane <= half for lane in targets):
        raise ValueError('expected nonempty even target lanes between 2 and half')
    highest = half+1
    n = 1 + (k-1)*2*half

    # Crossings of the lanes, in physical path order. The first crosses downward.
    lanes = [targets[0]]
    for a,b in zip(targets,targets[1:]):
        for lane in range(a,highest+1):
            lanes.append(lane)
            if lane == highest-1:
                lanes.extend([lane]*(a-2))
        lanes.extend([highest]*(b-1))  # one downward return and b-2 extra crossings
        lanes.extend(range(highest-1,b-1,-1))
    assert len(lanes)==n

    # Reverse odd lanes so consecutive lanes traverse the physical path oppositely.
    cols = sorted(range(n), key=lambda i:(lanes[i], i if lanes[i]%2==0 else -i))
    layers = tuple(r*n+c for c in cols for r in ((0,1,2) if c%2==0 else (2,1,0)))
    marks = tuple(n+2*half*i for i in range(k))
    return layers, marks


def assignment(k, *, half=None):
    if k < 1:
        raise ValueError('expected at least one marked cell')
    if half is None:
        half = 2*k+2
    if not isinstance(half, int) or half < 2 or half % 2:
        raise ValueError('expected an even sweep half-length of at least two')
    n = 1 + (k-1)*2*half
    labels = []
    for a,b,_ in hinges(3,n):
        r,c = divmod(a,n)
        below = (c%2==0) if b==a+n else (c//half)%2==0
        labels.append(int(not below) ^ ((r+c)%2))
    return n, ''.join(map(str,labels))


def verify_stack(n, bits, stack):
    """Check all fold constraints and return the bottom-to-top rank map."""
    assert sorted(stack)==list(range(3*n)) and maekawa(n,bits)
    rank = {v:i for i,v in enumerate(stack)}
    events = [[] for _ in stack]
    for (a,b,s), raw in zip(hinges(3,n),bits):
        r,c = divmod(a,n)
        if int(raw) ^ ((r+c)%2):
            a,b = b,a
        assert rank[a] < rank[b]
        events[a].append((s,b))
        events[b].append((s,a))
    pending = [[] for _ in range(4)]
    for i,v in enumerate(stack):
        for s,other in events[v]:
            if rank[other] > i:
                pending[s].append(other)
            else:
                assert pending[s].pop()==v
    assert not any(pending)
    return rank


def check(order):
    n,bits = assignment(len(order))
    stack,marks = construct(order)
    rank = verify_stack(n,bits,stack)
    assert tuple(sorted(range(1,len(marks)+1),key=lambda i:rank[marks[i-1]])) == tuple(order)
    return n


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('order',type=int,nargs='*')
    parser.add_argument('--check-through',type=int)
    args = parser.parse_args()
    if args.check_through is not None:
        for k in range(1,args.check_through+1):
            for order in permutations(range(1,k+1)):
                n = check(order)
            print(f'{k} marks, {n} columns: all {factorial(k)} orders verified', flush=True)
    else:
        n = check(args.order)
        print('columns:',n,'labels:',assignment(len(args.order))[1])
        stack,marks = construct(args.order)
        print('marked cell IDs:', *marks)
        print('full layer order:', *stack)
