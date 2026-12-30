"""Check the scale optimizations by full arrangements on small inputs.

Enumerate fitting sums, support changes and integer crossings, retaining
even corners that cannot be minimizers. No hull algorithm or binary search
is used for the reference computation.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import ceil, floor, gcd
from random import Random

import scale_bounds as sb


@lru_cache(None)
def lines(W, a, b):
    return tuple((i, j) for i in range(W//a + 1)
                 for j in range(W//b + 1) if i*a + j*b <= W)


def support(rows, t):
    d, u = t.denominator, t.numerator
    return F(max(i*d + j*u for i, j in rows), d)


@lru_cache(None)
def events(rows, U):
    ts = {F(0), F(U)}
    for (i, j), (k, l) in product(rows, repeat=2):
        if j > l and 0 < k-i < U*(j-l):
            t = F(k-i, j-l)
            if support(rows, t) == i+j*t:
                ts.add(t)
    return ts


def cross(rows, U, shift):
    low = shift + support(rows, F(0))
    high = shift + support(rows, F(U))
    for m in range(ceil(low), floor(high)+1):
        # Largest t at which all lines lie below the requested level.
        yield min((F(m) - shift - i)/j for i, j in rows if j)


def colors(X, Y):
    D = X.denominator * Y.denominator // gcd(X.denominator, Y.denominator)
    W, H = int(X * D), int(Y * D)
    A, s = divmod(W, D)
    B, t = divmod(H, D)
    least = D*A*B + A*t + B*s + max(0, s+t-D)
    return F(least, D)


def oracle(W, H, a, b):
    upper = W*H//(a*b)
    hcap, vcap = (W//b)*(H//a), (W//a)*(H//b)
    candidates = {(k, v) for k in range(hcap+1) for v in range(vcap+1)
                  if k + v <= upper}
    best = None
    visits = 0
    for rev, x, y in ((False, a, b), (True, b, a)):
        A, B = lines(W, x, y), lines(H, x, y)
        M = (y + x - 1) // x
        # Both walls are integral at M, on their last slopes q,s.
        # F(M)/M <= 4Mqs. For t >= 4M+2 we have
        # F/t >= floor(X)floor(Y)/t >= qs(t-1)^2/t > 4Mqs.
        end = 4*M + 2
        ts = events(A, end) | events(B, end)
        sums = tuple({(i+k, j+l) for (i, j), (k, l) in product(A, B)})
        for rows in (A, B, sums):
            ts.update(cross(rows, end, F(0)))
        for t in ts:
            if t > 0:
                z = colors(support(A, t), support(B, t))/t
                best = z if best is None else min(best, z)
                visits += 1
        for rows, cols, flip in ((A, B, rev), (B, A, not rev)):
            fixed = events(rows, M) | set(cross(rows, M, F(0)))
            base = events(cols, M) | set(cross(cols, M, F(0)))
            for z in fixed:
                X = support(rows, z)
                for w in base | set(cross(cols, M, X)):
                    c = colors(X, support(cols, w))
                    d = c.denominator * z.denominator * w.denominator
                    u, v = (w, z) if flip else (z, w)
                    l, r, bound = int(d*u), int(d*v), int(d*c)
                    candidates = {(h, f) for h, f in candidates if l*h + r*f <= bound}
                    visits += 1
    return candidates, best, visits


def exhaustive():
    boards = [(W, H, a, b)
              for b in range(3, 8) for a in range(2, b)
              for W in range(b, 11) for H in range(b, W+1)]
    rng = Random(14471)
    for _ in range(40):
        a = rng.randrange(3, 13)
        b = rng.randrange(a+1, 2*a+1)
        boards.append((rng.randrange(b, 3*b+1), rng.randrange(b, 3*b+1), a, b))
    boards.extend([(14, 13, 3, 4), (23, 22, 3, 7)])
    visits = counts = strict = 0
    for board in boards:
        feasible, best, tests = oracle(*board)
        visits += tests
        bound, scale = sb.common(*board)
        assert bound == best, (board, best, bound)
        rule = sb.inequality(*board, scale)
        assert rule.h == rule.v and F(rule.bound, rule.h) == bound
        opt = max(h+v for h, v in feasible)
        assert opt == sb.upper(*board)
        strict += opt < floor(best)
        for n in range(1, opt + 2):
            counts += 1
            expected = sorted(h for h, v in feasible if h + v == n)
            answer = sb.orientations(*board, n)
            assert ([] if answer is None else list(range(answer[0], answer[1]+1))) == expected
            proof = sb.exclusion(*board, n)
            assert (proof is None) == bool(expected)
            if proof is not None:
                assert sb.verify(*board, n, proof)
                assert sb.verify_pair(*board, n, sb.positive_pair(*board, n))
    print(len(boards), "boards,", counts, "totals,", visits, "scale tests,",
          strict, "strict improvements")


if __name__ == "__main__":
    exhaustive()
