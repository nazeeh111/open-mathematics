"""Finite checks of the complementary-divisor isometry and compression.

Usage: python3 exchange_examples.py    (Python 3.10+, no -O)
All inputs are constructed from ordinary sign words. Laurent polynomials are
dictionaries keyed by integer exponents. These examples exercise the maps,
including inverse images, even common factors and nontrivial compression.
They do not replace the proofs for general moduli.
"""
from collections import Counter
from itertools import product

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")


def add(a, b, sign=1):
    out = Counter(a)
    out.update({i: sign*v for i, v in b.items()})
    return {i: v for i, v in out.items() if v}


def mul(a, b):
    out = Counter()
    for i, x in a.items():
        for j, y in b.items():
            out[i+j] += x*y
    return {i: v for i, v in out.items() if v}


def divide(f, d):
    assert all(c % d == 0 for c in f.values())
    return {i: c//d for i, c in f.items()}


def shift(f, k):
    return {i+k: c for i, c in f.items()}


def star(f, sign=1):
    return {-i: c*sign for i, c in f.items()}


def perp(h):
    return star(h[1], -1), star(h[0])


def inner(h, k):
    return add(mul(star(h[0]), k[0]), mul(star(h[1]), k[1]))


def coordinates(h, k, d):
    return divide(inner(h, k), d), divide(inner(perp(h), k), d)


def compose(h, k, d=1):
    return tuple(divide(add(mul(x, k[0]), mul(y, k[1])), d) for x, y in zip(h, perp(h)))


def split(pair, divisor=2):
    return tuple(divide(add(*pair, sign), divisor) for sign in (1, -1))


def from_binary(pair):
    n = len(pair[0])
    assert all(set(row) == set(range(n)) and all(abs(c) == 1 for c in row.values())
               for row in pair)
    assert inner(pair, pair) == {0: 2*n}
    return split(pair)


def ten():
    # Find a genuine length-ten pair by matching ordinary autocorrelations.
    seen = {}
    for tail in product((1, -1), repeat=9):
        row = dict(enumerate((1,) + tail))
        signature = tuple(sum(row[i]*row[i+k] for i in range(10-k)) for k in range(1, 10))
        opposite = tuple(-c for c in signature)
        if opposite in seen:
            return row, seen[opposite]
        seen[signature] = row
    raise ArithmeticError("No length-ten pair")


def double(pair, stride):
    return split((pair[0], shift(pair[1], stride)), 1)


def seed(w, n):
    return tuple(divide(add(x, shift(y, n-1)), 2) for x, y in zip(w, perp(w)))


def probes(w, g, d):
    return [w, g, perp(g), ({-7: d}, {}), ({}, {11: -d})]


def check_exchanges(pair, w, g):
    n = len(pair[0])
    m = n//2
    reversed_w = from_binary((pair[0], shift(star(pair[1]), n-1)))
    reversed_g = seed(reversed_w, n)
    count = 0
    for d in range(1, m+1):
        if m % d:
            continue
        e = m//d

        def forward(h):
            x, y = coordinates(g, h, d)
            return y, shift(x, n-1)

        def backward(k):
            return compose(g, (shift(k[1], 1-n), k[0]), e)

        left, right = probes(w, g, d), probes(reversed_w, reversed_g, e)
        for h in left:
            k = forward(h)
            coordinates(reversed_w, k, e)
            assert backward(k) == h
        for k in right:
            h = backward(k)
            coordinates(w, h, d)
            assert forward(h) == k
        for h, j in zip(left, left[1:] + left[:1]):
            assert divide(inner(h, j), d) == divide(inner(forward(h), forward(j)), e)
        count += 1
    return count


def check_compression(w, h, d):
    c, e = w
    p, q = h
    s = min(e)
    if set(e) != set(shift(c, s)):
        return 0
    assert set(q) == set(shift(p, s)) and set(p) <= set(c)

    def pack(row):
        result = {}
        for i, v in row.items():
            k, r = divmod(i, 2*s)
            assert r < s and k*s+r not in result
            result[k*s+r] = v
        return result

    compressed_pair = pack(c), pack(shift(e, -s))
    shorter = from_binary(compressed_pair)
    column = split((pack(p), pack(shift(q, -s))))
    assert inner(column, column) == {0: d//2}
    coordinates(shorter, column, d//2)
    return 1


def main():
    one = ({0: 1}, {0: 1})
    two = double(one, 1)
    four = double(two, 2)
    # The final stride two deliberately places two nonempty runs in each row.
    eight = double(double(two, 4), 2)
    ten_pair = ten()
    twenty = double(ten_pair, 10)
    exchanges = compressions = 0
    for left, right in product((two, four, eight, ten_pair, twenty), (two, four)):
        d = len(left[0])
        h = from_binary(left)
        a, b = from_binary(right)
        j = ({d*i: c for i, c in a.items()}, {d*i+d-1: c for i, c in b.items()})
        w = compose(h, j)
        pair = split(w, 1)
        assert from_binary(pair) == w
        g = seed(w, len(pair[0]))
        assert inner(h, h) == {0: d} and compose(h, coordinates(h, g, d)) == g
        exchanges += check_exchanges(pair, w, g)
        compressions += check_compression(w, h, d)
    assert compressions == 8
    print(exchanges, "divisor exchanges, 10 integral factorizations,", compressions, "compressions")


if __name__ == '__main__':
    main()
