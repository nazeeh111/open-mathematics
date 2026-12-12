"""Tests for the lower bound under changes of the Williams ranks.

All sampled sign and integral identities use exact arithmetic. The final
trigonometric checks use floating point only to test finite sums. They
are not used to certify asymptotic estimates.
"""
from fractions import Fraction as Q
from math import cos, gcd, pi, sin, sqrt
from random import Random

from mixed import orders, profile


def frac(t):
    return t % 1


def B(t):
    return frac(t) - Q(1, 2)


def tent(t):
    x = frac(t)
    return 2*min(x, 1-x)


def sign(t):
    return (t > 0)-(t < 0)


def branch(t):
    return sign(Q(1, 2)-frac(t)) if frac(t) else 0


def kernel(x, y):
    return min(x, y)-x*y


def main_term(p, b):
    t = Q(2*b+1, 4*p)
    y = [p*tent(Q(x, p)+t)-Q(1, 2) for x in range(p)]
    assert all(z.denominator == 1 for z in y) and y[0] == b
    return [None]+[int(z)-(z > b) for z in y[1:]]


def grid():
    cases = 0
    rng = Random(998)
    for p in [3, 5, 7, 11, 17, 23, 37, 89]:
        n = p-1
        shifts = list(orders(p))
        for b in sorted({0, 1, n//2, n//4, int(0.211325*p)}):
            base = main_term(p, b)
            assert base[1:] == [shifts[b][(-1)**b*x % p] for x in range(1, p)]
            theta = Q(2*b+1, 4*p)
            for radius in (0, 1, 3):
                perm = list(range(n))
                for j in range(0, n, radius+1):
                    part = perm[j:j+radius+1]
                    rng.shuffle(part)
                    perm[j:j+radius+1] = part
                col = [None]+[perm[x] for x in base[1:]]
                dis = [0]+[col[x]-base[x] for x in range(1, p)]
                assert max(map(abs, dis)) <= radius
                for k in range(n+1):
                    assert 0 <= sum(perm[:k])-k*(k-1)//2 <= radius**2
                for c in range(2, p-1):
                    inv = pow(c, -1, p)
                    linear = sum(dis[x]*sum(sign(base[x]-base[h*x % p])
                                            for h in (c, inv))
                                 for x in range(1, p))
                    err = profile(p, col, c)-profile(p, base, c)-linear
                    assert 0 <= err <= 4*radius*sum(
                        abs(base[x]-base[c*x % p]) <= 2*radius
                        for x in range(1, p))
                    assert profile(p, col, c) == profile(p, col, inv)
                    cases += 1
            for x in range(1, p):
                t = Q(x, p)
                for h in range(2, p):
                    lhs = sign(base[x]-base[h*x % p])
                    rhs = (2*tent(t+theta)-1 +
                           2*branch(t+theta)*(B((h-1)*t)-B((h+1)*t+2*theta)))
                    assert lhs == rhs
    print("Rank signs, partial sums and linearization passed in", cases, "cases.")


def signed_remainder(m, p):
    return (m+p//2) % p-p//2


def modular_frequencies():
    """Two ways of counting the nonzero determinant terms of the lemma."""
    cases = 0
    for p in [3, 5, 11, 17, 29, 47]:
        h = p//2
        for m in (1, h//2+1, min(p-1, 10)):
            counts, grouped = {}, {}
            for d in range(-m, m+1):
                for q in range(1, m+1):
                    if not d or gcd(d, q) != 1:
                        continue
                    for j in range(-h, h+1):
                        if not j:
                            continue
                        k = signed_remainder(j*d*pow(q, -1, p), p)
                        if j*d == k*q:
                            assert j % q == 0 and k == j//q*d
                        else:
                            assert max(abs(j*d), abs(k*q))*2 >= p
                            key = (abs(j).bit_length(), abs(k).bit_length())
                            counts[key] = counts.get(key, Q(0))+Q(p, abs(j*k))
            # Group by signed products before testing the detector.
            buckets = {}
            for q in range(1, m+1):
                for k in range(-h, h+1):
                    if k:
                        buckets.setdefault(k*q % p, []).append((q, k))
            for j in range(-h, h+1):
                for d in range(-m, m+1):
                    for q, k in buckets.get(j*d % p, ()):
                        if j*d != k*q and gcd(d, q) == 1:
                            key = (abs(j).bit_length(), abs(k).bit_length())
                            grouped[key] = grouped.get(key, Q(0))+Q(p, abs(j*k))
            assert counts == grouped
            cases += 1
    print("Frequency counts by signed products matched", cases, "direct enumerations.")


def integrals():
    """Integrate on all breakpoints, using midpoints on the affine pieces."""
    count = 0
    for theta in [Q(1, 16), Q(1, 10), Q(5, 47)]:
        alpha = 2*theta
        for u in range(2, 11):
            for v in range(1, u):
                if gcd(u, v) != 1:
                    continue
                d, s = u-v, u+v
                cuts = {Q(0), Q(1)}

                def add(a, c):
                    for k in range(-2*v-5, a+2*u+5):
                        t = Q(k-c, a)
                        if 0 < t < 1:
                            cuts.add(t)

                # Odd displacement about -theta, even signed profile.
                def F(t):
                    return 1 if tent(t) < Q(2, 5) else -2

                def change(t):
                    return branch(t+theta)*F(t+theta)

                for h in [u, v]:
                    for c in [0, -alpha, theta, theta-Q(1, 2),
                              theta-Q(1, 5), theta+Q(1, 5)]:
                        add(h, c)
                for h, c in [(d, 0), (s, alpha), (d, d*theta),
                             (s, d*theta), (1, Q(1, 5)), (1, Q(-1, 5))]:
                    add(h, c)
                cuts = sorted(cuts)
                corr = linear = reduced = Q(0)
                for lo, hi in zip(cuts, cuts[1:]):
                    x = (lo+hi)/2
                    length = hi-lo
                    corr += length*(frac(u*x) < alpha)*(frac(v*x) < alpha)
                    linear += length*(change(u*x)-change(v*x))*sign(
                        tent(u*x+theta)-tent(v*x+theta))
                    reduced += length*F(x)*(B(s*x+d*theta)-B(d*x+d*theta))
                assert corr-alpha**2 == kernel(frac(u*alpha), frac(v*alpha))/(u*v), (theta,u,v,corr)
                assert linear == 2*d*reduced/(u*v), (theta,u,v,linear,reduced)
                count += 1
    print("Exact interval and even-profile transformations passed for", count, "ratios.")


def changes_and_powers():
    """Build Latin tables using both row powers and column-dependent swaps."""
    trials = 0
    for p in (11, 17, 23, 29, 41, 89):
        n = p-1
        squares = {x*x % p for x in range(1, p)}
        for b in (0, n//2, int(0.211325*p)):
            a = main_term(p, b)
            # Swap ranks in just one half of the columns. The row has
            # unchanged rank set because both arguments have the same sign
            # under the quadratic character.
            w = list(a)
            for i in range(0, n, 2):
                x, y = a.index(i), a.index(i+1)
                if (x in squares) == (y in squares):
                    w[x], w[y] = w[y], w[x]
            if a == w:
                continue
            rows = [None]+[[w[s*r % p] if s in squares else a[s*pow(r, -1, p) % p]
                           for s in range(1, p)] for r in range(1, p)]
            assert all(sorted(t) == list(range(n)) for t in rows[1:])
            assert all(sorted(t) == list(range(n)) for t in zip(*rows[1:]))
            for c in range(2, p):
                total = sum(abs(x-y) for r in range(1, p)
                            for x, y in zip(rows[r], rows[c*r % p]))
                assert 2*total == n*(profile(p, a, c)+profile(p, w, c))
                trials += 1
    print("Latin row-ratio averages with two powers and separate edits passed", trials, "tests.")


def periodic():
    """Check the integral substitutions including the negative slope."""
    trials = 0
    for step in (1, 2, 3, 5):
        for r in (-4, -2, 1, 2, 3, 4):
            for q in (1, 2, 3, 5, 7):
                if gcd(step*r, q) > 1:
                    continue
                # Midpoints integrate exactly on each common cell for
                # the piecewise constant test times the affine sawtooth.
                gamma = Q(1, 4)
                n = 4*abs(r)*q*step*3
                def g(t):
                    return (2, -1, 4)[int(3*frac(t))]
                left = right = folded = 0
                for i in range(n):
                    x = Q(2*i+1, 2*n)
                    left += g(q*x)*B(step*r*x+gamma)
                    right += g(x)*B(step*r*x+q*gamma)
                    folded += sum(g((x+j)/step) for j in range(step))*B(r*x+q*gamma)
                assert left*q == right and right*step == folded
                trials += 1
    print("Progression and folding substitutions passed", trials, "integral checks.")


def boxes():
    alpha = (1-1/sqrt(3))/2
    th = pi*alpha
    checks = 0
    for width in (4, 8, 16, 32, 64, 128):
        big = 4*width
        def mode(j, y):
            return sum((1+cos(0.3*k*j))*sin(k*y)/(k*k*j) for k in range(1, 6))

        main = signed = 0.0
        for u in range(big, 2*big):
            for v in range(width, 2*width):
                if gcd(u, v) != 1:
                    continue
                d, s = u-v, u+v
                w = -cos(d*th)*cos(s*th)
                assert abs(w+(cos(2*u*th)+cos(2*v*th))/2) < 1e-12
                main += w*kernel(frac(u*alpha), frac(v*alpha))
                signed += w*d*(mode(s, d*th)-mode(d, d*th))
                checks += 1
        print(f"Box {big:3d} by {width:3d}  mean {main/(big*width):.6f}  "
              f"sine test {signed/(big*width):+.6f}")
    assert abs(main/(big*width)-1.5/pi**4) < .003
    print("Trigonometric weights checked at", checks, "coprime pairs.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so that checks are active.")
    changes_and_powers()
    periodic()
    grid()
    modular_frequencies()
    integrals()
    boxes()
