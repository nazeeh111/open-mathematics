"""Check the switch inequalities on two layers and the vote bound up to 16383 bits."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def target(x):
    for j in (0,7):
        a, g = bool(x >> j & 3), x >> (j+2) & 3 == 3
        if a == g:
            return int(a)
        if a:
            return int((x >> (j+4) & 7).bit_count() >= 2)
    return 1


def ladder():
    cube = range(1 << 14)
    labels = [target(x) for x in cube]
    assert all(labels[x] <= labels[x | (1 << i)] for x in cube for i in range(14))
    switches = 15 | (15 << 7)
    chosen = 12 | (12 << 7)
    reached = [x for x in cube if x & switches == chosen]
    assert len(reached) == 64 and all(labels[x] for x in reached)
    flipped = [x ^ (1 << i) for x in reached for i in (2,3,9,10)]
    assert len(set(flipped)) == 256 and not any(labels[x] for x in flipped)
    cases = 0
    for start in (0,7):
        prev = switches & ((1 << start)-1)
        for known in range(prev+1):
            chance = Q(1, 1 << (prev ^ known).bit_count())
            for count in range(4):
                for group in combinations(range(start+4,start+7),count):
                    mask = sum(1 << i for i in group)
                    for answers in product((0,1), repeat=count):
                        value = sum(b << i for i,b in zip(group,answers))
                        face = [x for x in cube if x & (mask | known) == (value | (chosen & known))]
                        pos = Q(sum(labels[x] for x in face),len(face))
                        mean = Q(sum((x >> (start+4) & 7).bit_count() >= 2
                                     for x in face),len(face))
                        if min(mean,1-mean) >= Q(1,4):
                            assert min(pos,1-pos) >= chance / 16
                        for i in range(start,start+4):
                            pivot = Q(sum(labels[x] != labels[x ^ (1 << i)] for x in face),
                                      len(face))
                            assert pivot <= chance / 2
                            cases += 1
    print(len(reached), "continuations,",len(flipped),"distinct flips,",cases,"switch estimates")


def streams(v):
    """Count fair answer strings still good after every prefix."""
    length = v//128
    left = v-length
    threshold = v//2+1
    # Build the probability for each possible initial count. Doubled
    # deviation of the fair binomial from the center uses only O(length)
    # central binomial coefficients.
    if left % 2:
        center = (left+1)//2
        count = 1 << (left-1)
    else:
        center = left//2
        count = ((1 << left)+comb(left,center))//2
    count -= sum(comb(left,i) for i in range(center,threshold))
    p = [Q(count,1 << left)]
    for j in range(1,length+1):
        p.append(p[-1]+Q(comb(left,threshold-j),1 << left))
    square = sum(comb(length,i)*(2*q-1)**2 for i,q in enumerate(p))/(1 << length)
    assert 128*square <= 1
    good = []
    for k in range(length,-1,-1):
        good.append([Q(1,4) <= q <= Q(3,4) for q in p])
        if k:
            p = [(a+b)/2 for a,b in zip(p,p[1:])]
    assert p == [Q(1,2)]
    paths = [1]
    for keep in reversed(good[:-1]):
        paths = [(a+b)*ok for a,b,ok in zip(paths+[0],[0]+paths,keep)]
    bad = 1-Q(sum(paths),1 << length)
    assert bad <= 4*square <= Q(1,32)
    if v >= 8193:
        assert bad > 0
    print(v,"votes,",length,"early positions,",bad,"bad streams")


if __name__ == "__main__":
    ladder()
    for n in (129,255,511,1023,2047,4095,8193,16383):
        streams(n)
