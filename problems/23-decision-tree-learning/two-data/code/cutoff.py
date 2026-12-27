"""Independent finite checks for signed differences and the two partner runs."""
from collections import Counter
from functools import cache
from itertools import permutations, product
import json

from census import tables
from learner import bits, demand, submasks


@cache
def support(n, t):
    return sum(i for i in bits((1 << n)-1)
               if any((t >> x ^ t >> (x ^ i)) & 1 for x in range(1 << n)))


def delta(t, j, x):
    return sum((-1)**((j ^ z).bit_count()) * (t >> ((x & ~j) | z) & 1)
               for z in submasks(j))


def exterior_tests():
    out = Counter()
    for t in tables(4):
        s = support(4, t)
        if not s:
            continue
        coeff = delta(t,s,0)
        if not coeff:
            demand(s == 15, 'vanishing top coefficient below arity four')
            out['zero_top'] += 1
            continue
        out['nonzero_top'] += 1
        for j in range(1,16):
            values = {delta(t,j,x) for x in submasks(15 ^ j)}
            demand(bool(values-{0}) == (not j & ~s), 'containment')
            demand((len(values) == 1 and 0 not in values) == (j == s), 'equality')
            out['signed_faces'] += 1
            if j & ~s or (s ^ j).bit_count() <= 1:
                demand(values == {delta(t,j,0), delta(t,j,15)}, 'constant exteriors')
                out['constant_tests'] += 1
    demand(out['zero_top'], 'failed to test coefficient limitation')
    return dict(out)


def ordered():
    # Four data positions. A section uses the first three. The fourth
    # is deliberately queried before them. Every later position is
    # queried only while constancy has not been certified, with the
    # question order chosen from previous answers.
    out = Counter()
    for t in tables(3):
        if support(3,t) != 7:
            continue
        out['profiles'] += 1
        for w in product((1,2,3,5,9,83,129,191,277), repeat=4):
            p = w[0]*w[1]*w[2]
            v = max(257,p*w[3])
            if 2*p < v:
                continue
            out['instances'] += 1
            upper = sum(1 << i for i,m in enumerate(w) if m > 2)
            j = 7 & upper
            demand(j and upper.bit_count() <= 3, 'upper path length')
            k = j.bit_count()
            pay = 1
            for i in bits(j):
                pay *= w[i.bit_length()-1]
            demand(v <= (1 << (4-k))*pay and pay*pay > v, 'significance')
            # A lower word is supplied before any high answers.
            words = (0,15) if k >= 2 else (0,5,10,15,3,12,6,9)
            # The last list projects onto both bits of any exterior pair.
            demand(any(delta(t,j,z & ~upper & 7) for z in words), 'no exterior')
            out['strong_singletons' if k == 1 else 'larger_sets'] += 1
    # Separately exercise chronological forcing with an extraneous
    # upper position. This is a test of the transcript lemma alone.
    for t in tables(3):
        if support(3,t) != 7:
            continue
        for u in (1,2,4,3,5,6):
            for order in permutations((1,2,4)):
                for z in range(8):
                    if not delta(t,u,z):
                        continue
                    hit = False
                    for script in range(8):
                        left = list(order)
                        paid = 8
                        seen = 0
                        # Include an unrelated upper request. Its answer
                        # influences all later choices of question.
                        x, offset = 0, 1
                        back = script & 1
                        while (t >> x ^ t >> (x | (7 ^ seen))) & 1:
                            i = left.pop(-1 if back else 0)
                            if i & u:
                                b = (script >> offset) & 1
                                offset += 1
                                paid |= i
                            else:
                                b = int(bool(z & i))
                            x |= i*b
                            seen |= i
                            back ^= b
                        if not u & ~paid:
                            demand(offset <= 3 and paid != u, 'did not include foreign input')
                            hit = True
                            break
                    demand(hit, 'no chronological script')
                    out['forced_scripts'] += 1
    return dict(out)


def partners():
    # Name the giant 4 and its partners 1,2. For each hidden
    # orientation, turning the appropriate input is necessary on
    # a single common word. This test includes majority and both
    # possible directions of a one-sided mixed profile.
    out = Counter()
    types = []
    for t in tables(3):
        if support(3,t) != 7 or delta(t,4,0) or delta(t,4,3):
            continue
        types.append(t)
        for a in (1,2):
            b = 3 ^ a
            if not delta(t,4,a):
                continue
            demand(delta(t,a,4) == delta(t,b,3) == 1, 'one common direction')
            out['orientations'] += 1
            for x, i in ((4,a), (3,b)):
                for order in permutations((1,2,4)):
                    z = x ^ i
                    def path(y):
                        asked = low = 0
                        for j in order:
                            if not (t >> low ^ t >> (low | (7 ^ asked))) & 1:
                                break
                            asked |= j
                            low |= y & j
                        return asked
                    demand(path(x) & i and path(z) & 4, 'failed pivot charge')
                    out['turns'] += 1
    demand(len(types) == 5, 'wrong number of hidden profiles')
    return dict(types=types, **out)


if __name__ == '__main__':
    print(json.dumps(dict(faces=exterior_tests(), order=ordered(), partners=partners()),
                     indent=2, sort_keys=True))
