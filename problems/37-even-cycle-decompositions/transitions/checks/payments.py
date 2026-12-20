"""Finite checks for the component appendix. Run with python3 -B payments.py."""
from collections import Counter

def codes(length, target=0):
    ones = (1 << length) - 1
    spaces = {frozenset((0, target, ones, ones ^ target))}
    while len(next(iter(spaces))) < (1 << (length // 2)):
        larger = set()
        for space in spaces:
            for x in range(1, ones):
                if x not in space and all((x & y).bit_count() % 2 == 0 for y in space):
                    larger.add(space.union(x ^ y for y in space))
        spaces = larger
    return spaces

for length in (2, 4, 6, 10):
    target = 15 if length == 10 else 0
    spaces = codes(length, target)
    assert len(spaces) == {2: 1, 4: 3, 6: 15, 10: 135}[length]
    for space in spaces:
        pairs = [x for x in space if not x & target and x.bit_count() == 2]
        if target:
            assert pairs
        else:
            assert len(pairs) == length // 2 and sum(pairs) == (1 << length) - 1
    print('length', length, 'target indicator', target, 'self-dual extensions', len(spaces))

counts = Counter()
for kind in ['N','A']:
    for d in range(6):
        for g in range(min(4,2*d)+1):
            b = 2*d-g
            for c in range(g+1):
                for t in range(6):
                    if (g == c and t) or t < g-c:
                        continue
                    for ell in range(6):
                        for a in range(ell+1):
                            if ell and not a:
                                continue
                            k = b+t+ell
                            cut = 2*d+2*a
                            if cut < 6:
                                continue
                            if kind == 'A' and cut+4-2*c < 6:
                                continue
                            if kind == 'N' and g and k < 2:
                                continue
                            payment = (6 if kind == 'A' else 4)-k-2*bool(g)
                            if payment <= 0:
                                continue
                            counts[(kind,d,bool(g))] += 1
                            if kind == 'N':
                                assert (d,a,ell,payment) == (0,3,3,1)
                            elif d >= 2:
                                assert d == 2 and payment == 1
                                if g:
                                    assert c >= 2 and a == ell == c-1
                                else:
                                    assert a == ell == 1
                            else:
                                assert payment <= 6-2*d-ell and cut <= 10
                                if cut >= 10:
                                    assert (d,a,ell,payment) == (0,5,5,1)
print('positive nonsingleton payment parameter cases', dict(counts))
