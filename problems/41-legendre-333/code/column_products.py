"""Recover pairs of sign columns by a product modulo 37. No search bound is used."""
from itertools import combinations, product
from pathlib import Path
from math import isqrt
import json

from check_pair import all_lags, check

ROOT = Path(__file__).resolve().parents[1]
SIGNS = tuple(product((-1, 1), repeat=9))
ZERO = (0,) * 9


def positions(j):
    return tuple((37*r + 297*j) % 333 for r in range(9))


def rowimage(x, a):
    return tuple(sum(x[i]*a[(s+i) % 9] for i in range(9)) % 37 for s in range(9))


def key(x, y, d=1):
    return tuple((a+d*b) % 37 for a, b in zip(x, y, strict=True))


def profile(x, y):
    if (any(len(v) != 9 or sum(v) != 1 or
            any(type(a) is not int or a % 2 == 0 for a in v) for v in (x, y))
            or all_lags(x, y) != [594]+[-74]*8):
        raise ValueError("invalid row totals")


def encode(pair):
    """Take a pair with the length-nine equations. Also record the first moment."""
    if (len(pair) != 2 or any(len(v) != 333 or
            any(type(i) is not int or i not in (-1, 1) for i in v) for v in pair)):
        raise ValueError("two sign words of length 333 required")
    a, b = pair
    x, y = [[sum(v[r::9]) for r in range(9)] for v in pair]
    profile(x, y)
    products = []
    for j in range(37):
        ij = positions(j)
        s = []
        for k in range(9):
            # Use the original positions. A step of 37 increases r by 1.
            s.append(sum(x[i % 9]*a[(i+37*k) % 333]+y[i % 9]*b[(i+37*k) % 333]
                         for i in ij) % 37)
        products.append(tuple(s))
    return x, y, products, sum(i*t for i, t in enumerate(a)) % 37


def candidates(x, y, products):
    # Retain all collisions in each half-list and in the product.
    first = {}
    for a in SIGNS:
        first.setdefault(rowimage(x, a), []).append(a)
    second = [(rowimage(y, b), b) for b in SIGNS]
    for word in products:
        if len(word) != 9 or any(type(c) is not int or not 0 <= c < 37 for c in word):
            raise ValueError("bad product")
        yield [(a, b) for t, b in second for a in first.get(key(word, t, -1), ())]


def decode(x, y, products, first_moment):
    """Return the unique sign array subject to the recorded data and margin energy."""
    profile(x, y)
    if (len(products) != 37 or type(first_moment) is not int or
            not 0 <= first_moment < 37):
        raise ValueError("invalid product count or moment")
    choices = list(candidates(x, y, products))
    if any(not c for c in choices) or sum(len(c) > 1 for c in choices) > 3:
        raise ValueError("no lift with the required margins")
    hits = []
    for columns in product(*choices):
        if sum(sum(a)**2+sum(b)**2 for a, b in columns) != 650:
            continue
        if sum(j*sum(a) for j, (a, _) in enumerate(columns)) % 37 != first_moment:
            continue
        rows = [[0]*333, [0]*333]
        for j, pair in enumerate(columns):
            for w, a in zip(rows, pair):
                for i, sign in zip(positions(j), a):
                    w[i] = sign
        if [[sum(w[r::9]) for r in range(9)] for w in rows] == [list(x), list(y)]:
            hits.append(rows)
    if len(hits) != 1:
        raise ValueError("expected one completion")
    return hits[0]


def obstruction():
    q, c = 427423, 38939696979
    assert all(q % i for i in range(2, isqrt(q)+1))
    assert q % 37 == 36 and c % q != 2
    assert 172+81*c == 7379377*q and 7379377 % q == 113186
    a, b = 0, 1
    for _ in range(37):
        a, b = (c*a+b) % (q*q), -a % (q*q)
    assert (a, b) == (0, 1)
    # Independent real norm of 172+81(z+1/z) from the cyclic recurrence.
    m, n = 1, 91
    for _ in range(17):
        m, n = n, 172*n-81**2*m
    assert n % q == 0 and n % (q*q) != 0
    assert pow(167, 3, 9) == 8 and 2*668*18 < 167**2
    for e in (2*i*i for i in (1, 3, 5, 7, 9)):
        for E in range(6, 55, 8):
            for projection in (0, 2*74**2):
                assert (projection > 668*E-222*e or
                        6*74**2-projection > 668*(54-E))


def repeated_columns(x, y):
    """Hold the profile and the products fixed while changing the moment."""
    def build(w, signs, n3, plus):
        k = len(signs)
        totals = [3]*(n3//2) + [1]*plus + [-1]*(37-k-n3-plus) + [-3]*(n3//2)
        remaining = [(37-k+v-sum(signs))//2 for v in w]
        cols = [[h]*9 for h in signs]
        for target in totals:
            col = [-1]*9
            for r in sorted(range(9), key=lambda r: -remaining[r])[:(9+target)//2]:
                remaining[r] -= 1
                col[r] = 1
            cols.append(col)
        assert not any(remaining)
        return [cols[i % 37][i % 9] for i in range(333)]

    for k, n3, plus, same, want in [(2, 16, 10, 10, {12, 30}),
                                     (3, 6, 10, 19, {4, 5, 23})]:
        seen = set()
        for pos in combinations(range(k), (k+1)//2):
            signs = [1 if i in pos else -1 for i in range(k)]
            pair = [build(x, signs, n3, plus), build(y, [-s for s in signs], n3, same)]
            code = encode(pair)
            assert code[2].count(ZERO) == k
            if seen:
                assert code[:-1] == fixed
            fixed = code[:-1]
            seen.add(code[-1])
            assert decode(*code) == pair
        assert seen == want


def verify():
    if not __debug__:
        raise RuntimeError("enable Python assertions to run the column checks")
    obstruction()
    labels = ("trivial", "distinct", "id1-axes", "id3-axes", "id4", "id5", "id1", "id3")
    for label in labels:
        example = ROOT / "evidence" / "witnesses" / (label+".json")
        pair = json.loads(example.read_text())
        code = encode(pair)
        recovered = decode(*code)
        assert recovered == pair
        # These tests intentionally use examples with incorrect lag equations.
        assert not check(recovered)["accepted"]
        if label != "trivial":
            continue
        x, y, words, mom = code
        control = list(candidates(x, y, [ZERO]))[0]
        assert set(control) == {((1,)*9, (-1,)*9), ((-1,)*9, (1,)*9)}
        # Count all images for this one profile by direct enumeration.
        repeated_columns(x, y)
        a = [rowimage(x, v) for v in SIGNS]
        b = [rowimage(y, v) for v in SIGNS]
        assert len({bytes(key(i, j)) for i in a for j in b}) == 2**18-1
        try:
            decode(x, y, words, (mom+1) % 37)
        except ValueError:
            pass
        else:
            raise AssertionError("wrong moment accepted")
    print("Column products checked on eight sign arrays and one full alphabet.")


if __name__ == "__main__":
    verify()
