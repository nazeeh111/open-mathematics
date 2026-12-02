"""Exact interval tiling obstruction for reflected four-tap filters over F5."""
from collections import deque
from math import gcd
from itertools import product


def tiles(r, s):
    result = []
    for middle in (r+s, s):
        indices = (0, r, 2*s, 2*s+r, middle)
        if len(set(indices)) == 5:
            result.append(sum(1 << k for k in indices))
    return result


def tile_length(r, s, cap=1000000):
    shapes = tiles(r,s)
    queue = deque([(0,0)])
    seen = {0}
    while queue:
        mask, count = queue.popleft()
        if mask & 1:
            choices = [mask]
        else:
            choices = [mask | shape for shape in shapes if not mask & shape]
        for choice in choices:
            nxt = choice >> 1
            if nxt == 0:
                return count+1
            if nxt not in seen:
                seen.add(nxt)
                if len(seen)>cap:
                    raise RuntimeError((r,s,cap))
                queue.append((nxt,count+1))
    return None


def first_return(r, s):
    """Every first-return word, rejecting the certificate if a live branch remains."""
    shapes = tiles(r, s)
    frontier = [(0, ())]
    returns = []
    for j in range(32):
        next_frontier = []
        for mask, starts in frontier:
            choices = [(mask, starts)] if mask & 1 else [
                (mask | tile, starts + ((j, index),))
                for index, tile in enumerate(shapes) if not mask & tile
            ]
            for filled, marks in choices:
                remaining = filled >> 1
                if remaining:
                    next_frontier.append((remaining, marks))
                else:
                    returns.append((j+1, marks))
        frontier = next_frontier
        if not frontier:
            break
    assert not frontier
    return returns


def gram(epsilon):
    cols = [((1,-epsilon,-1),(1,0,1)), ((1,0,1),(1,epsilon,-1))]
    for i,j,k in product(range(2),range(2),range(-2,3)):
        val=sum(a[t]*b[t+k] for a,b in zip(cols[i],cols[j]) for t in range(3) if 0<=t+k<3)
        assert val == (5 if i==j and k==0 else 0)


if __name__=='__main__':
    gram(1)
    gram(-1)
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('--max-degree',type=int,default=32)
    args=cli.parse_args()
    passed=[]
    count=0
    for r in range(1,args.max_degree):
        for s in range(1,args.max_degree+1-r):
            if r==s or gcd(r,s)!=1:
                continue
            count+=1
            n=tile_length(r,s)
            if n:
                passed.append((r,s,n))
    expected = {(1,3): ((0,0),(2,1)), (2,3): ((0,0),(1,1)),
                (3,1): ((0,1),(4,0)), (4,1): ((0,1),(3,0))}
    for ratio, starts in expected.items():
        assert first_return(*ratio) == [(10, starts)]
    if args.max_degree == 32:
        assert count == 322 and set(passed) == {(r,s,10) for r,s in expected}
    print('ordered ratios',count,'admitted tilings',passed)
