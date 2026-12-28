"""Check the column, switching and Fourier arguments on small instances.

All fields in the reports come from exact integer or rational operations.
The finite examples illustrate identities, not the asymptotic constants.
"""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
from json import dumps

from selector_exact import learn
from trees import bits, demand, predict, summary


def show(**fields):
    print(dumps(fields, sort_keys=True), flush=True)


def pins(group):
    places = tuple(bits(group))
    for values in product((0, 1, 2), repeat=len(places)):
        yield (sum(i for i, b in zip(places, values) if b == 1),
               sum(i for i, b in zip(places, values) if b == 2))


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub-1) & mask


def simple(rows):
    rows = set(rows)
    return {p for p in rows if not any(q != p and q & p == q for q in rows)}


def compatible(rows, yes, no):
    return sorted(p & ~yes for p in rows if not p & no)


def span(columns, mask):
    found = {0}
    for i in bits(mask):
        c = columns[i.bit_length()-1]
        found |= {x ^ c for x in found}
    return found


def columns():
    triples = set()
    for u in product(range(8), repeat=3):
        if u[0] ^ u[1] ^ u[2] == 1 and len(span(u, 7)) == 8:
            triples.add(u)
    overlap = [0, 0, 0]
    for u in triples:
        for v in product(range(8), repeat=3):
            for i in range(3):
                overlap[i] += u[:i]+v[i:] in triples
    demand(overlap == [576, 768, 1536], 'joint counts')
    show(dimension=3, columns=6, configurations=8**6, joint=overlap)

    checks = duplicates = 0
    for u in product(range(4), repeat=4):
        # Each column encodes (offset, one generating entry), low bit first.
        addresses = tuple(sum(((col ^ ((col >> 1)*x)) & 1) << i
                              for i, col in enumerate(u)) for x in (0, 1))
        for z in (0, 1):
            match = [x if z else x ^ 15 for x in addresses]
            cols = [c ^ z for c in u]
            spans = [span(cols, i) for i in range(16)]
            base = simple(p for p in range(16) if not any(p & x == p for x in match))
            for yes, no in pins(15):
                if 1 in spans[yes]:
                    continue
                free = 15 ^ yes ^ no
                # Direct test of the closure on the pinned cube.
                direct = simple(p for p in subsets(free)
                                if not any((yes | p) & ~x == 0 for x in match))
                quotient = set()
                for p in subsets(free):
                    together = spans[yes | p]
                    if 1 in together and len(together) == len(spans[yes]) << p.bit_count():
                        value = 1
                        for i in bits(p):
                            value ^= cols[i.bit_length()-1]
                        if value in spans[yes]:
                            quotient.add(p)
                demand(direct == quotient, 'quotient mismatch')
                lifted = []
                for p in subsets(15 ^ no):
                    if len(spans[p]) != 1 << p.bit_count():
                        continue
                    value = 0
                    for i in bits(p):
                        value ^= cols[i.bit_length()-1]
                    if value == 1:
                        lifted.append(p & ~yes)
                demand(compatible(base, yes, no) == sorted(lifted), 'projection mismatch')
                duplicates += len(lifted) > len(set(lifted))
                checks += 1
    show(dimension=2, columns=4, configurations=4**4, checked=checks,
         duplicates=duplicates)


def switching():
    # Two conjunctions, two majorities per conjunction, five bits per majority.
    small = [i for i in range(32) if i.bit_count() == 3]
    by_group = [[p << (5*j) for p in small] for j in range(4)]
    a, b, c, d = by_group
    rows = ([x | y for x in a+b for y in c+d],
            [x | y for g, h in ((a, b), (c, d)) for x in g for y in h])
    checks = changes = duplicates = 0
    for ones, zeros in pins(sum(1 << (5*i) for i in range(4))):
        q = (ones | zeros).bit_count()
        for z, original in enumerate(rows):
            yes, no = (ones, zeros) if z else (zeros, ones)
            kept = compatible(original, yes, no)
            duplicates += len(kept) > len(set(kept))
            for reduce in (False, True):
                chosen = simple(kept) if reduce else kept
                demand(len(chosen)**2 * 4**q >= len(original)**2, 'Jensen cost')
                checks += 1
                # A first adverse observation in each remaining group.
                for i in bits(sum(1 << (5*j) for j in range(4)) & ~(yes | no)):
                    count = sum(bool(p & i) for p in chosen)
                    after = compatible(original, yes, no | i)
                    if reduce:
                        after = simple(after)
                    demand(len(after) <= len(chosen)-count, 'adverse branch')
                    changes += 1
    show(rows=list(map(len, rows)), checks=checks, adverse=changes, duplicates=duplicates)


def transform(data):
    a = list(data)
    length = 1
    while length < len(a):
        for i in range(0, len(a), 2*length):
            for j in range(i, i+length):
                x, y = a[j], a[j+length]
                a[j], a[j+length] = x+y, y-x
        length *= 2
    return a


def support(data):
    a = transform(data)
    return {i: Fraction(y, len(a)) for i, y in enumerate(a) if y}


def profile(data):
    a = transform(data)
    totals = [0]*len(a).bit_length()
    for i, x in enumerate(a):
        totals[i.bit_count()] += abs(x)
    return [Fraction(v, len(a)) for v in totals]


def mass(coefficients, t, private=False):
    return sum(v*t**k for k, v in enumerate(coefficients) if k or not private)


def words(free, ones):
    for p in reversed(list(subsets(free))):
        yield p | ones


def spectral():
    for label, pair in enumerate(((85, 170), (90, 165))):
        a = support(int(x in pair) for x in range(256))
        for bit in bits(255):
            for val in (0, bit):
                b = support(int(x in pair) for x in words(255 ^ bit, val))
                projected = {(i & (bit-1)) | ((i & ~(2*bit-1)) >> 1): abs(w)
                             for i, w in a.items()}
                demand(len(projected) == len(a), 'collision')
                demand(projected == {i: abs(w) for i, w in b.items()}, 'projection')
        show(address=label, masks=len(a), pins=16)
    inner = profile(1 if x.bit_count() >= 2 else -1 for x in range(8))

    def gate(x):
        return int(bool(x & 8) and (x & 7).bit_count() >= 2)

    def f(x):
        return 1 if gate(x)+gate(x >> 4)+gate(x >> 8) >= 2 else -1

    cases = 0
    gaps = {}
    for yes, no in pins(240):
        free = 4095 ^ yes ^ no
        start = profile(f(x) for x in words(free, yes))
        after = [profile(f(x) for x in words(free ^ 8, yes | v)) for v in (0, 8)]
        tie = profile(int(gate(x >> 4)+gate(x >> 8) == 1)
                      for x in words(free & ~15, yes))
        for t in (Fraction(1), Fraction(3, 4), Fraction(1, 2)):
            gain = mass(start, t, True)-sum(mass(row, t, True) for row in after)/2
            lower = mass(tie, t)*(t*mass(inner, t)-(1-t))/2
            demand(gain >= lower, 'trigger comparison')
            gaps[t] = min(gaps.get(t, gain-lower), gain-lower)
            cases += 1
    show(gain_cases=cases, minimum_slack={str(t): str(v) for t, v in gaps.items()})


def addresses():
    # On eight controls the two labels each receive two opposite addresses.
    labels = {85: 0, 170: 0, 90: 1, 165: 1}

    def oracle(x):
        control = x & 255
        if control in labels:
            return int((x >> (11+2*labels[control])) & 3 == 3)
        if any(control & ~a == 0 for a in labels):
            return 0
        if any(a & ~control == 0 for a in labels):
            return 1
        return int(bool(x & 256) or x & 1536 == 1536)

    n = 15
    all_bits = (1 << n)-1
    data = [oracle(x) for x in range(1 << n)]
    demand(all(not y or all(data[x | i] for i in bits(all_bits ^ x))
               for x, y in enumerate(data)), 'monotonicity')
    stats = {}
    out = learn(n, 1 << 11, Fraction(1, 4), oracle, stats=stats)
    size, depth = summary(out)
    demand(all(predict(out, x) == y for x, y in enumerate(data)), 'wrong label')
    show(inputs=n, addresses=labels, labels=len(data), leaves=size, depth=depth,
         membership=stats.get('queries'), positives=sum(data))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('case', choices=['columns', 'switching', 'spectral', 'addresses'])
    globals()[parser.parse_args().case]()
