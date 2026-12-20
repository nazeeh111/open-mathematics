#!/usr/bin/env python3
"""Independent terminal and lift checker. Uses no modules from the project.

For n=170 or 10, n divides 510. Thus f^512=f^2 in F_2[z]/(z^n-1).
A unit must satisfy f^510=1. This gives an iff test and f^509 as inverse.
The two moduli z^n-1 and J have the same irreducible divisors for even n.
"""
import argparse
import collections
import hashlib
import itertools
from pathlib import Path
import time

BASE = Path(__file__).resolve().parent


def insist(ok, *what):
    if not ok:
        raise ValueError(what)


def poly(a, b):
    """Ordinary convolution. Carry-free by packing each coefficient into a byte."""
    # Inputs have degree < n <= 170. No coefficient can reach 256.
    p = int.from_bytes(a, 'little') * int.from_bytes(b, 'little')
    return bytes(t & 1 for t in p.to_bytes(len(a) + len(b) - 1, 'little'))


def cyclic(a, b):
    n = len(a)
    insist(n == len(b) and n < 256)
    c = poly(a, b) + b'\x00'
    return bytes(x ^ y for x, y in zip(c[:n], c[n:]))


def bits(a):
    return sum(t << i for i, t in enumerate(a))


def flip(a):
    return bytes(t ^ 1 for t in a)


def check_mirror(s):
    insist(flip(s) == s[::-1], 'mirror violation', s)


def identity(s, t):
    n = len(s)
    both = bytes(a & b for a, b in zip(s, t))
    j = bytes([1] * n)
    lhs = poly(s, t)
    rhs = poly(j, both)
    for i, (x, y) in enumerate(zip(lhs, rhs)):
        if x ^ y != (i == n - 1):
            return i
    return None


def terminal(s):
    n = len(s)
    insist(n in (10, 170) and s[0])
    check_mirror(s)
    # Square and multiply from the leading 1 bit of 509.
    power = s
    for bit in bin(509)[3:]:
        power = cyclic(power, power)
        if bit == '1':
            power = cyclic(power, s)
    if cyclic(power, s) != bytes([1]) + bytes(n-1):
        return None, 'nonunit', None
    # z^(n-1) times the inverse, then choose the representative with t[0]=1.
    t = power[1:] + power[:1]
    if not t[0]:
        t = flip(t)
    check_mirror(t)
    bad = identity(s, t)
    return t, ('passed' if bad is None else 'identity'), bad


def fold(s, k):
    v = bytearray(k)
    for i, a in enumerate(s):
        v[i % k] ^= a
    return bytes(v)


def lifts(v, n):
    """Solve all mirror and reduction equations by column elimination.

    Start with upper half 1s only. Changing a mirror pair toggles two
    residue bits, possibly the same one twice. Keep preimages of pivots
    and a basis for the kernel. This also handles fixed orbits.
    """
    k, m = len(v), n // 2
    span, kernel = {}, []

    def reduce_mask(z, preimage):
        while z:
            top = z.bit_length()
            if top not in span:
                break
            col, old = span[top]
            z ^= col
            preimage ^= old
        return z, preimage

    base = ((1 << m) - 1) << m
    for i in range(m):
        a, b = i, n - 1 - i
        col, pair = reduce_mask((1 << (a % k)) ^ (1 << (b % k)),
                                (1 << a) | (1 << b))
        if col:
            span[col.bit_length()] = col, pair
        else:
            kernel.append(pair)
    need = bits(v) ^ bits(fold(bytes(m) + bytes([1] * m), k))
    residual, s = reduce_mask(need, base)
    if residual:
        return
    insist(len(kernel) == (n - k + 1) // 2)
    for j in range(1 << len(kernel)):
        if j:
            s ^= kernel[(j & -j).bit_length() - 1]
        word = bytes((s >> i) & 1 for i in range(n))
        check_mirror(word)
        insist(fold(word, k) == v)
        yield word


def distance_parity(k, row):
    # Directed, diameters occur twice.
    u = 0
    for x in row:
        for y in row:
            if x != y:
                u ^= 1 << ((y - x) % k)
    return u


def split_by_colours(k, singles, extra):
    # Exhaust subsets up to global colour exchange by a Gray walk.
    # A toggle switches every incident edge, independently of neighbours.
    # The duplicated site is permanently in both rows.
    initial = list(singles) + ([extra] if extra >= 0 else [])
    parity = distance_parity(k, initial)
    edges = []
    for x in singles:
        e = 0
        for y in singles:
            if x != y:
                e ^= (1 << ((y-x) % k)) ^ (1 << ((x-y) % k))
        edges.append(e)
    for j in range(1 << (len(singles) - 1)):
        if j:
            parity ^= edges[(j & -j).bit_length() - 1]
        if parity == 0:
            gray = j ^ (j >> 1)
            rows = [[x for i, x in enumerate(singles) if gray >> i & 1 == b]
                    for b in range(2)]
            if extra >= 0:
                for row in rows:
                    row.append(extra)
            insist(distance_parity(k, rows[0]) == distance_parity(k, rows[1]))
            return rows
    return None


def projections(k, t, p, d, extra):
    """Form G mod 2 from both rows of K, then W, without using D0."""
    rows = split_by_colours(k, d, extra)
    insist(rows is not None, 'no split', k, d, extra)
    g = [bytearray(k), bytearray(k)]
    # A contributes to its own row. B swaps the rows and reflects.
    for which, starts in enumerate(rows):
        for x in starts:
            for i, a in enumerate(t):
                row = int(i >= p) ^ which
                r = a + x if not which else 169 - x - a
                g[row][r % k] ^= 1
    v = bytes(g[0][r] ^ g[1][(169-r) % k] for r in range(k))
    w = bytes(g[1][r] ^ g[0][(169-r) % k] for r in range(k))
    insist(bytes(x ^ y for x, y in zip(v, w)) == fold(bytes([1]*170), k))
    return v


def validate(k, f, data):
    p, *tail = data
    t, d, extra = tail[:5], tail[5:-1], tail[-1]
    insist(p == (4 if f == 7 else f), k, p, f)
    insist(len(set(t)) == 5 and len(set(d)) == len(d))
    insist(all(0 <= a < k for a in t + d))
    insist((extra == -1 and len(d) == 17) or
           (extra not in d and 0 <= extra < k and len(d) == 15))
    insist(distance_parity(k, t[:p]) == distance_parity(k, t[p:]))
    # Build orbit populations from original mirror pairs, not b formulas.
    def label(y):
        return tuple(sorted((y % k, (169-y) % k)))
    goal = collections.Counter(label(y) for y in range(85))
    seen = collections.Counter(label(y + x)
                               for x in d + ([extra]*2 if extra >= 0 else []) for y in t)
    insist(seen.keys() <= goal.keys() and sum(seen.values()) == 85)
    insist(all((seen[a] - count) % 2 == 0 for a, count in goal.items()))
    reg = [a for a in goal if min(a) >= 170-k]
    spent = sum((seen[a]-1)//2 for a in reg)
    insist(spent <= (170-k)//4, k, f, data, spent)
    v = projections(k, t, p, d, extra)
    words = list(lifts(v, 170))
    insist(len(words) == len(set(words)) == 2**((171-k)//2))
    return spent, {s if s[0] else flip(s) for s in words}


def read_data(path, min_k, max_k):
    lines = iter(path.read_text().splitlines())
    records, masks, totals = set(), set(), collections.Counter()
    for k in range(max_k, min_k-1, -1):
        for f in (3, 4, 7, 5):
            passed = 0
            while True:
                tag, *tokens = next(lines).split()
                values = list(map(int, tokens))
                insist(k == values[0])
                if tag == 'end':
                    _, family, nt, ns, small, nodes, leaves, hits = values
                    insist(family == f and passed == hits)
                    insist(nt*k == ns and 0 <= small <= leaves and nodes >= 0)
                    totals.update(templates=nt, starts=ns, small=small, leaves=leaves,
                                  hits=hits, nodes=nodes)
                    break
                insist(tag == 'hit')
                key = (k, f, tuple(values[2:7]), tuple(sorted(values[7:-1])), values[-1])
                insist(key not in records, key)
                records.add(key)
                passed += 1
                spent, words = validate(k, f, values[1:])
                print('hit', k, f, 'extra', values[-1], 'cost', spent,
                      'lifts', len(words), 'new', len(words - masks))
                masks.update(words)
    insist(next(lines, None) is None)
    print('totals', dict(totals))
    return masks


def compare(masks, path):
    reasons = collections.Counter()
    rows = []
    failures = collections.Counter()
    for s in sorted(masks, key=lambda w: bits(w[:85])):
        t, reason, bad = terminal(s)
        reasons[reason] += 1
        if reason == 'passed':
            raise ValueError(('ordinary identity passes', bits(s), bits(t)))
        if bad is not None:
            failures[bad] += 1
        answer = '-' if t is None else format(bits(t), 'x')
        rows.append(f'{bits(s):x}\t{answer}\t{reason}\n')
    text = ''.join(rows).encode('ascii')
    insist(text == path.read_bytes(), 'terminal TSV mismatch')
    print('terminal', len(rows), dict(reasons), 'first mismatching coefficient',
          sorted(failures.items()), 'sha256', hashlib.sha256(text).hexdigest())


def controls():
    # Directly test the terminal solver on every normalized length-10 mask.
    n = 10
    words = [bytes(x) + flip(bytes(x)[::-1])
             for x in itertools.product((0, 1), repeat=n//2)]
    reasons = collections.Counter()
    for s in words:
        if s[0]:
            actual = [t for t in words if t[0] and identity(s, t) is None]
            t, reason, _ = terminal(s)
            insist(actual == ([t] if reason == 'passed' else []))
            reasons[reason] += 1
    insist(reasons['passed'] > 0 and reasons['nonunit'] > 0)
    for k in range(6, 10):
        groups = collections.defaultdict(set)
        for s in words:
            groups[fold(s,k)].add(s)
        for v in itertools.product((0,1), repeat=k):
            insist(set(lifts(bytes(v), n)) == groups.get(bytes(v), set()))
    # Every ordered length-10 binary pair with X0=Y0=1, via direct correlations.
    corr = collections.defaultdict(list)
    for tail in itertools.product((-1, 1), repeat=9):
        x = (1,) + tail
        ac = tuple(sum(u*v for u,v in zip(x, x[j:])) for j in range(1,n))
        corr[ac].append(x)
    pairs = checks = collisions = 0
    for ac, xs in list(corr.items()):
        ys = corr.get(tuple(-a for a in ac), ())
        for x, y in itertools.product(xs, ys):
            pairs += 1
            c = [(a+b)//2 for a,b in zip(x,y)]
            e = [(a-b)//2 for a,b in zip(x,y)]
            g = [[(a - b)//2 for a,b in zip(c,e[::-1])],
                 [(a + b)//2 for a,b in zip(e,c[::-1])]]
            s = bytes(int(a == b) for a,b in zip(x,y))
            t = bytes(int(a == b) for a,b in zip(x,y[::-1]))
            if not t[0]:
                t = flip(t)
            insist(terminal(s) == (t,'passed',None))
            for k in range(6,10):
                for sig in (1,-1):
                    reduced = [[sum(row[i]*sig**(i//k) for i in range(r,n,k))
                                for r in range(k)] for row in g]
                    mass = sum(abs(a) for row in reduced for a in row)
                    collisions += mass < 5
                    insist(5 - 2*((n-k)//4) <= mass <= 5)
                    insist(sum(a*a for row in reduced for a in row) == 5)
                    v = bytes((reduced[0][i] + reduced[1][(n-1-i)%k]) % 2
                              for i in range(k))
                    insist(s in set(lifts(v,n)))
                    checks += 1
    insist(pairs > 0)
    print('controls', dict(reasons), 'pairs', pairs, 'signed folds', checks,
          'strict losses', collisions, 'lift targets', sum(2**k for k in range(6,10)))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--records', type=Path, default=BASE.parent/'records/collisions.txt')
    parser.add_argument('--lifts', type=Path, default=BASE.parent/'records/lifts.tsv')
    parser.add_argument('--minimum', type=int, default=151)
    parser.add_argument('--maximum', type=int, default=166)
    args = parser.parse_args()
    start = time.process_time()
    controls()
    compare(read_data(args.records, args.minimum, args.maximum), args.lifts)
    print('cpu', time.process_time()-start)
