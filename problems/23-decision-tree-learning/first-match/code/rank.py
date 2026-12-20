"""Check every column increment after an injective finite specialization.

The proof uses distinct polynomial tags in characteristic two. Here the tags
of the n-dimensional cube are evaluated modulo u**7 + u + 1 for n <= 7.
All inverses are checked. A row is an input and a column is a monomial
times a power of the input's tag. Rank uses exact row operations. The
target dimensions come separately from simulating the first d successes.
"""
from collections import Counter
from math import comb
import json


def product(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x >= 128:
            x ^= 131
        y >>= 1
    return z


mult = tuple(bytes(product(x, y) for y in range(128))+bytes(128) for x in range(128))
inv = [0] + [row.index(1) for row in mult[1:]]


def extend(basis, v):
    for i in range(len(v)):
        a = v[i]
        if a:
            if i in basis:
                multiple = basis[i].translate(mult[a])
                v = (int.from_bytes(v, 'little') ^
                     int.from_bytes(multiple, 'little')).to_bytes(len(v), 'little')
            else:
                basis[i] = v.translate(mult[inv[a]])
                assert basis[i][i] == 1 and not any(basis[i][:i])
                return True
    return False


def measure(n, d):
    """Direct scan, stopping after d ones or at the end."""
    hits = Counter()
    for x in range(1 << n):
        positions = []
        for i in range(n):
            if x >> i & 1:
                positions.append(i)
                if len(positions) == d:
                    break
        hits[tuple(positions)] += 1
    return list(hits.values())


def check(n, d):
    count = 1 << n
    x = range(count)
    curr = bytes([1])*count
    direct = measure(n, d)
    indices = [s for s in x if s.bit_count() <= d]
    bases = [{}, {}]
    checked = 0
    trace = []
    for h in range(count):
        before = len(bases[0])
        b = h.bit_length()
        if before < count:
            for s in indices:
                col = bytes(curr[t] if t & s == s else 0 for t in x)
                extend(bases[0], col)
                checked += 1
                if h == 0 or s.bit_count() == d and s >> b << b == s:
                    assert extend(bases[1], col)
        expected = sum(min(v, h+1) for v in direct)
        assert len(bases[0]) == len(bases[1]) == expected
        assert expected-before == (comb(n-b, d) if h else len(indices))
        trace.append(expected-before)
        curr = bytes(mult[t][curr[t]] for t in x)
    assert len(bases[0]) == count
    return dict(n=n, d=d, slots_tested=checked, increments=trace)


def mutation():
    # Coincident tags lose the Vandermonde step even on two points.
    b = {}
    assert extend(b, bytes([1, 1]))
    assert not extend(b, bytes([0, 0]))
    assert extend(b, bytes([0, 1]))
    # The first omitted bit matters at a non-power of two.
    n, d, h = 6, 2, 6
    raw = measure(n, d)
    jump = sum(k > h for k in raw)
    assert jump == 3 and jump != comb(n-h.bit_count(), d)


def run():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert all(mult[t][inv[t]] == 1 for t in range(1, 128))
    mutation()
    checks = [check(n, d) for n in range(1, 8) for d in range(1, n+1)]
    return dict(inverses_checked=127,
                caps=sum(1 << row['n'] for row in checks),
                computed_columns=sum(row['slots_tested'] for row in checks),
                data=checks)


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
