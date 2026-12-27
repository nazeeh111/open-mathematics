"""Subset sums at the first matching and dimensions of the score spaces."""
from collections import Counter
from itertools import permutations, product
from math import comb

from profiles import label, optimum, play, require


def subsets(m):
    return range(1 << m)


def rows_of_weights(m, middle, raw):
    """Return H[A,R] for R the image of A, with the complement taken here."""
    full = (1 << m)-1
    n = 2*m
    for a in subsets(m):
        size = m-a.bit_count()
        sums = {}
        for b in subsets(m):
            if b.bit_count() <= size:
                y = a | (full ^ b) << m
                for row in middle:
                    y = play(y, row)
                copies = 1 << (size-b.bit_count()) if raw else 1
                sums[b] = Counter({label(n, y): copies})
        for j in range(m):
            bit = 1 << j
            for b in sums:
                if b & bit:
                    sums[b].update(sums[b ^ bit])
        for b, weights in sums.items():
            if b.bit_count() == size:
                yield (a, full ^ b), weights


def submasks(mask):
    s = mask
    while True:
        yield s
        if s == 0:
            return
        s = (s-1) & mask


def boxes(m, middle, raw=True):
    """Group mass by pi(D) = R. For distinct cut words the scale is 2**m."""
    full = (1 << m)-1
    outputs = {}
    for a, b in product(subsets(m), repeat=2):
        if a.bit_count()+b.bit_count() <= m:
            x = a | ((full ^ b) << m)
            for row in middle:
                x = play(x, row)
            outputs[a, b] = label(2*m, x)
    for d in subsets(m):
        for r in subsets(m):
            if d.bit_count() != r.bit_count():
                continue
            counts = Counter()
            for a in submasks(d):
                for b in submasks(full ^ r):
                    counts[outputs[a, b]] += 1 if raw else 1 << (a.bit_count()+b.bit_count())
            yield (d, r), counts


def images(m, pi):
    im = [0] * (1 << m)
    for a in range(1, len(im)):
        t = (a & -a).bit_length()-1
        im[a] = im[a & (a-1)] | (1 << pi[t])
    return im


def joint(m, middle, raw=True):
    """Small reference algorithm. The faster search can prune partial bijections."""
    data = dict(rows_of_weights(m, middle, raw))
    answer = None
    for pi in permutations(range(m)):
        weights = Counter()
        for a, r in enumerate(images(m, pi)):
            weights.update(data[a, r])
        require(sum(weights.values()) == (4 if raw else 3)**m, "multiplicity")
        lost, v, f = optimum(2*m, weights)
        if answer is None or lost < answer[0]:
            answer = lost, tuple((i, m+j) for i, j in enumerate(pi)), v, f
    return answer


def dimension(m, k):
    p = min(k, 2*m-k)//2
    return 1+sum((comb(m, j)-comb(m, j-1))**2 for j in range(1, p+1))


def both_ends(m):
    def kinds(k):
        r = 2*m-k
        return min(3, k)*min(3, r)+min(2, k-1)*min(2, r-1)
    return dimension(m, m)+sum(kinds(k)*dimension(m, k) for k in range(1, 2*m))
