"""Integer counts for the AND truncation error in different characteristics."""
from fractions import Fraction
from math import comb
import json
from paths import require, law, mobius, subsets


def fails(m, r, d, p):
    if m < d:
        return False
    value = (-1)**(m-d) if m == r else comb(m-r-1, m-d)
    return bool(value % p if p else value)


def brute():
    comparisons = 0
    for l in range(1, 9):
        n = 1 << l
        for a in range(n):
            mis = n-1-a
            coeff = mobius([int((a ^ i) == n-1) for i in range(n)])
            for y in range(n):
                by_degree = [0]*(l+1)
                for t in subsets(y):
                    by_degree[t.bit_count()] += coeff[t]
                m, r = y.bit_count(), mis.bit_count()
                for d in range(1, l+1):
                    gap = int(y == mis)-sum(by_degree[:d])
                    closed = 0
                    if mis & ~y == 0 and d <= m:
                        closed = 1 if r == m else (1-2*((d-r) % 2))*comb(m-r-1, m-d)
                    require(gap == closed, (l, a, y, d))
                    comparisons += 1
    return comparisons


def lucas_weight(j, p):
    if not p:
        return Fraction(1)
    ans = Fraction(1)
    while j:
        j, r = divmod(j, p)
        ans *= Fraction(p-r, p)
    return ans


def rounded(q):
    return str((q.numerator*10**9 + q.denominator//2)//q.denominator)


def peak(d, p):
    # Each entry counts all compatible assignments to the m active bits.
    by_m, best, opt = [], Fraction(0), 0
    for l in range(d, 5*d+1):
        by_m.append(sum(comb(l, r) for r in range(l+1) if fails(l, r, d, p)))
        hits = sum(comb(l, j)*val for j, val in enumerate(by_m, d))
        err = Fraction(hits, 4**l)
        if err > best:
            best, opt = err, l
        # Every further length is bounded by the probability of no forbidden pair.
        if Fraction(3, 4)**(l+1) < best:
            break
    require(Fraction(3, 4)**(l+1) < best)
    m0 = 4*d//3
    base = Fraction(comb(m0, d)*2**d, 4**m0)
    require(base <= best <= 3*base)
    return dict(d=d, length=opt, cutoff=l, ratio_billionths=rounded(best/base))


def main():
    char = {}
    for p in (0, 2, 3, 5, 7):
        a = sum(Fraction(2, 3)**j*lucas_weight(j, p) for j in range(100))
        require(1 <= a <= 3)
        remain = 3*Fraction(2, 3)**100
        require(rounded(a) == rounded(a+remain))
        char[str(p)] = dict(limit_billionths=rounded(a),
                            maxima=[peak(d, p) for d in (6, 24, 96, 256)])
    tests = 0
    for d in range(1, 121):
        m = 4*d//3
        base = Fraction(comb(m, d)*2**d, 4**m)
        for l in range(d, 2*d+1):
            q = law(l, d)
            require(q <= Fraction(2, 3)**d)
            require(q <= 3*base)
            if l <= m:
                require(q <= 3*Fraction(comb(l, d)*2**d, 4**l))
            tests += 1
    print(json.dumps(dict(integer_tail_checks=brute(), envelope_checks=tests,
                          characteristic=char), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
