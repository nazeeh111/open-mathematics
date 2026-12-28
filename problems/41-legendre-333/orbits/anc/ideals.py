"""Integer tests of the possible mixed ideals for a word of period 111 fixed by 10.

The norm uses a trace matrix. The two order-19 characters are evaluated
in the ring with a formal nineteenth root, without packing the coefficients.
"""

from functools import cache
from itertools import product
from math import gcd, prod

def determinant(a):
    prev=1
    sign=1
    for k in range(len(a)-1):
        if not a[k][k]:
            i=next((i for i in range(k+1,len(a)) if a[i][k]),None)
            if i is None:return 0
            a[i],a[k]=a[k],a[i]
            sign=-sign
        pivot=a[k][k]
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                a[i][j]=(a[i][j]*pivot-a[i][k]*a[k][j])//prev
        prev=pivot
    return sign*a[-1][-1]

if not __debug__:
    raise SystemExit("Enable assertions.")

H = (1, 10, 100, -1, -10, -100)


@cache
def periods():
    units = {j for j in range(111) if gcd(j, 111) == 1}
    reps = []
    while units:
        z = min(units)
        orbit = {z * g % 111 for g in H}
        assert len(orbit) == 6 and orbit <= units
        reps.append(z)
        units -= orbit
    return [[tuple((a - b * g) % 111 for g in H) for b in reps] for a in reps]


def gram(t):
    # Tr(zeta^i)=(3[i=0 mod 3]-1)(37[i=0 mod 37]-1).
    assert len(t) == 111
    x = [sum(t[j::3]) for j in range(3)]
    y = [sum(t[j::37]) for j in range(37)]
    a = sum(t)
    v = [111 * t[j] - 3 * x[j % 3] - 37 * y[j % 37] + a for j in range(111)]
    return [[sum(v[k] for k in r) for r in row] for row in periods()]


@cache
def scale():
    q = determinant(gram([1] + [0] * 110))
    assert q > 0
    return q


def target(a):
    assert len(a) == 111 and sum(a) == 1 and set(a) <= {-3, -1, 1, 3}
    x = [(3 - z) // 2 for z in a]
    t = [167 * (i == 0) - sum(k * v for k, v in zip(x, x[i:] + x[:i])) for i in range(111)]
    assert all(t[i] == t[10 * i % 111] == t[-i] for i in range(111))
    return t


def norm(t):
    q, r = divmod(determinant(gram(t)), scale())
    assert not r
    return q


def order(p, n):
    return next(j for j in range(1, n) if pow(p, j, n) == 1)


@cache
def root(p, m):
    assert (p - 1) % m == 0 and m in (3, 37)
    for j in range(2, p):
        u = pow(j, (p - 1) // m, p)
        if u != 1:
            assert pow(u, m, p) == 1
            return min(pow(u, i, p) for i in range(1, m))
    raise AssertionError("no root")


def lift(q, m, p, e):
    r = q
    for i in range(1, e):
        l = p**i
        r -= l * ((pow(r, m, l * p) - 1) // l * pow(m * pow(r, m - 1, p), -1, p) % p)
        r %= l * p
    assert pow(r, m, p**e) == 1 and r % p == q
    return r


def lucas(v, k, p):
    a, b = 2, v
    for j in bin(k)[2:]:
        r = (a * b - v) % p
        if j == "1":
            a, b = r, (b * b - 2) % p
        else:
            a, b = (a * a - 2) % p, r
    return a


@cache
def trace_root(p):
    assert p % 37 == 36
    for j in range(3, p):
        if pow(j * j - 4, (p - 1) // 2, p) != p - 1:
            continue
        t = lucas(j, (p + 1) // 37, p)
        if t != 2:
            assert lucas(t, 37, p) == 2
            return min(lucas(t, i, p) for i in range(1, 19))
    raise AssertionError("no trace")


def locations(t, p, e):
    d = order(p, 111)
    assert d in (1, 2) and e % d == 0 and p % 111 in (1, 38, 73)
    m = e // d
    modulus = p**m
    w = lift(root(p, 3), 3, p, m) if p % 3 == 1 else None
    z = lift(root(p, 37), 37, p, m) if p % 37 == 1 else None

    def valuation(x):
        return sum(x % p**i == 0 for i in range(1, m + 1))

    def test(h):
        if d == 1:
            return valuation(
                sum(v * pow(w * pow(z, h, modulus), i, modulus) for i, v in enumerate(t))
            )
        if w is None:
            a = pow(z, h, modulus)
            b = [sum(t[i] * pow(a, i, modulus) for i in range(k, 111, 3)) for k in range(3)]
            return min(valuation(b[0] - b[2]), valuation(b[1] - b[2]))
        # The two conjugates of the missing root multiply to one.
        # Evaluate with the Lucas recurrence and read the two coefficients.
        r = lucas(trace_root(p), h * p ** (m - 1), modulus)
        assert lucas(r, 37, modulus) == 2 % modulus
        s, b = 0, 1
        x = y = 0
        for v in t:
            x += v * s
            y += v * b
            s, b = -w * b % modulus, w * (s + r * b) % modulus
        assert (s, b) == (0, 1)
        return min(valuation(x), valuation(y))

    rows = []
    for l in range(12 // d):
        v = test(pow(2, l, 37))
        if v:
            rows.append((p, d, l, v))
    assert sum(d * r[3] for r in rows) == e
    return rows


@cache
def kummer(p, ray):
    if p % 37 != 1:
        return 0
    z = root(p, 37)
    if not ray:
        x = (
            prod(pow((1 - pow(z, i, p)) * pow(1 - z, -1, p), i**4 % 37, p) for i in range(1, 37))
            % p
        )
    else:
        w = sum((1 if pow(i, 18, 37) == 1 else -1) * pow(z, i, p) for i in range(1, 37)) % p
        assert w * w % p == 37
        x = (5 + w) * pow(5 - w, -1, p) * pow((6 + w) * pow(6 - w, -1, p), 21, p) % p
    y = pow(x, (p - 1) // 37, p)
    return next(k for k in range(37) if pow(z, k, p) == y)


@cache
def auxiliary(p, s):
    if p % 3 != 1:
        return 0
    assert s in (15, 17) and p % 37 in (1, 36)
    w = root(p, 3)
    if p % 37 == 36:
        t = trace_root(p)
    else:
        z = root(p, 37)
        t = (z + pow(z, -1, p)) % p
    e = order(p, 19)
    # Accumulate factors (1-r x^i+c x^(2i)) modulo x^19-1.
    one = [1] + [0] * 18
    a = one
    for j in range(18):
        for u in (1, -1):
            v = pow(w, u, p)
            for i in range(1, 19):
                k = u * pow(i * pow(s, j, 19), -1, 19) % 19
                for _ in range(k):
                    a = [
                        (a[l] - t * v * a[l - i] + v * v * a[(l - 2 * i) % 19]) % p
                        for l in range(19)
                    ]
        t = (t * t - 2) % p

    def mul(x, y):
        return [sum(e * y[i - j] for j, e in enumerate(x)) % p for i in range(19)]

    y = one
    for b in bin((p**e - 1) // 19)[2:]:
        y = mul(y, y)
        if b == "1":
            y = mul(y, a)
    # Equality modulo Phi_19 amounts to a constant difference.
    ans = next(k for k in range(19) if len({(r - (i == k)) % p for i, r in enumerate(y)}) == 1)
    return ans * pow(e, -1, 19) % 19


def force(t, factors, ray):
    moving = []
    for p, e in factors:
        if p == 3 or p == 37:
            # Inertia on the ramified part and Frobenius on the other.
            if p == 3:
                assert 10 in {pow(3, i, 37) for i in range(36)}
            assert 10 % 3 == 1
            continue
        d = order(p, 111)
        group = {pow(p, i, 111) for i in range(d)}
        if 10 in group or 110 in group:
            continue
        moving.extend(locations(t, p, e))
    if not moving:
        return "fixed"
    # All valuation assignments, without subtracting their common minimum.
    options = [list(product(range(m + 1), repeat=3)) for p, d, l, m in moving]
    possible = [z for z in product(*options) if any(len(set(v)) > 1 for v in z)]
    for k, size in enumerate((37, 37, 19, 19)):
        if k == 1 and not ray:
            continue

        def weights(p, d, l, m):
            if size == 37:
                x = kummer(p, k == 1)
                b = pow(2, 17 if k else 31, 37)
            else:
                b = 15 if k == 2 else 17
                x = auxiliary(p, b)
            return [x * d * pow(b, l + 12 * i, size) % size for i in range(3)]

        coeff = [weights(*v) for v in moving]
        assert all(sum(ls) % size == 0 for ls in coeff)

        def score(z):
            return sum(
                q * (2 * v - a[3]) for u, l, a in zip(z, coeff, moving) for v, q in zip(u, l)
            )

        possible = [z for z in possible if score(z) % size == 0]
        if not possible:
            return ("c", "d", "e", "f")[k]
    return "open"
