"""Small independent check for irregular cycles. Uses Python integers only.

The coefficient of k squared in a cycle's minority positions vanishes
precisely for regular motion. For the two-word linear moment these
coefficients must give a dependence of the columns formed here.
"""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import json
if not __debug__:
    raise RuntimeError("Enable assertions.")


def columns(block):
    # Number noncentral mixed cycles in order of word, t, i, sign.
    cycle = {pow(2,i,37): i % 6 for i in range(36)}
    cycle[0] = 6
    out = []
    for k in (0,21):
        R = [block[k+7*(i%3)+cycle[i%37]] for i in range(111)]
        for t in range(3):
            for h in range(6):
                if abs(block[k+7*t+h]) == 3:
                    continue
                for sign in (1,-1):
                    start = (37*t + 75*sign*2**h) % 111
                    positions = [start*pow(10,j,111) % 111 for j in range(3)]
                    assert len(set(positions)) == 3
                    assert all(R[i] == block[k+7*t+h] for i in positions)
                    # Include every lag in Z/111, with no reflection reduction.
                    w = tuple(sum(R[i]*(R[(i-s)%111]-R[(i+s)%111])
                                  for i in positions) % 3 for s in range(111))
                    out.append(w)
    assert len(out) == 54
    return out


def combine(u,v,t):
    return tuple((a+t*b)%3 for a,b in zip(u,v))


def minus(x):
    return tuple(-v % 3 for v in x)


def check(block):
    columns_ = columns(block)
    # A dependence of weight at most three is a zero column, two columns
    # equal up to sign, or two signed columns summing to a third up to sign.
    seen = set(columns_) | set(map(minus,columns_))
    assert len(seen)==108 and (0,)*111 not in seen
    joined = defaultdict(list)
    four = []
    for i,j in combinations(range(54),2):
        for c in (1,-1):
            w = combine(columns_[i],columns_[j],c)
            assert w not in seen
            for k in (1,-1):
                for a,b,d in joined[w if k==1 else minus(w)]:
                    if b<i:
                        four.append((a,b,i,j,d,-k,-k*c))
            joined[w].append((i,j,c))
    assert len(four)==len(set(four))
    for a,b,i,j,d,r,s in four:
        assert combine(combine(columns_[a],columns_[b],d),
                       combine(columns_[i],columns_[j],s*r),r)==(0,)*111
    return four


def main():
    tables = json.loads((Path(__file__).parent/'equal.json').read_bytes())['profiles']
    assert len(tables)==9
    counts = []
    for k,w in enumerate(tables):
        four = check(w)
        counts.append(len(four))
        print(k,len(four),four)
    assert counts==[0,0,1,1,1,0,0,2,3]
    print('All nine matrices exclude one, two or three irregular cycles.')


if __name__ == '__main__':
    main()
