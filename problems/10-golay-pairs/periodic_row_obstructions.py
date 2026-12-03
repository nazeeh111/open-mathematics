"""Test affine images of the rows of arXiv:1310.5773, Sections 3.4–3.6."""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt
import json

DATA = {
    164: ((1, 37, 57, 133, 141), [
        ([4,5,6,10,11,12,16,20,23,25,30,33,46,51,60,65,123],
         [3,4,11,13,16,19,20,23,30,33,41,44,46,53,66,82,123]),
        ([1,3,4,6,10,12,13,16,22,23,25,33,34,39,44,46,123],
         [2,4,5,8,10,11,12,16,17,33,34,39,41,51,65,82,123]),
        ([4,5,6,8,11,13,20,22,24,30,33,34,39,43,44,65,123],
         [2,8,12,13,20,23,25,30,39,41,43,46,51,60,65,82,123])]),
    202: ((1,87,95,137,185), [
        ([2,4,9,11,12,13,18,20,22,24,25,26,38,41,50,51,53,55,67,76],
         [1,3,4,6,8,9,11,12,16,17,20,25,39,41,48,52,67,76,101])]),
    226: ((1,49,109,129,141,143,219), [
        ([1,3,4,5,6,9,10,15,16,36,40,41,43,78,99,113],
         [5,8,12,13,15,21,22,24,26,33,34,40,43,78,99]),
        ([3,7,12,13,16,18,20,21,22,40,41,43,55,78,99,113],
         [1,2,3,5,10,13,24,26,36,39,40,41,43,78,99])])
}


def correlations(word, n):
    return [n-k-2*(((word ^ (word >> k)) & ((1 << (n-k))-1)).bit_count())
            for k in range(1, n)]


def affine_images(support, n):
    mask = (1 << n)-1
    result = set()
    for unit in range(1, n):
        if gcd(unit, n) != 1:
            continue
        word = sum(1 << ((unit*j) % n) for j in support)
        for _ in range(n):
            result.add(word)
            word = ((word << 1) & mask) | (word >> (n-1))
    return result


@lru_cache(None)
def tests(n, bound):
    result = []
    for p in range(3, bound+1, 2):
        if any(p % d == 0 for d in range(2, isqrt(p)+1)):
            continue
        for t in range(p):
            if pow((t*t-4) % p, (p-1)//2, p) != p-1:
                continue
            # L_k(t) = z^k + z^-k when t = z + z^-1.
            vals, deriv = [2, t], [0, 1]
            for _ in range(2, n):
                vals.append((t*vals[-1]-vals[-2]) % p)
                deriv.append((vals[-2]+t*deriv[-1]-deriv[-2]) % p)
            result.append((p, vals[1:], deriv[1:]))
    return result


def obstruction(n, ac, bound):
    for p, vals, deriv in tests(n, bound):
        if (n-sum(map(int.__mul__, ac, vals))) % p == 0:
            if sum(map(int.__mul__, ac, deriv)) % p:
                return p
    return None


def enumerate_cases(n, group, seeds, bound):
    all_words = set()
    for pair in seeds:
        supports = [{i*u % n for i in reps for u in group} for reps in pair]
        acs = [correlations(sum(1 << i for i in s), n) for s in supports]
        assert all(acs[0][k]+acs[0][-1-k]+acs[1][k]+acs[1][-1-k] == 0
                   for k in range(n-1))
        for s in supports:
            all_words.update(affine_images(s, n))
    # Reversal preserves the entire ordinary autocorrelation vector.
    reps = {min(w, int(f'{w:0{n}b}'[::-1], 2)) for w in all_words}
    certificates = Counter()
    remaining = []
    for word in sorted(reps):
        ac = correlations(word, n)
        p = obstruction(n, ac, bound)
        if p is None:
            remaining.append(hex(word))
        else:
            certificates[p] += 1
    return dict(length=n, affine_rows=len(all_words), reversal_classes=len(reps),
                first_obstruction_by_prime=dict(sorted(certificates.items())),
                unexcluded=remaining)


if __name__ == '__main__':
    for n, (group, seeds) in DATA.items():
        print(json.dumps(enumerate_cases(n, group, seeds, 151)), flush=True)
