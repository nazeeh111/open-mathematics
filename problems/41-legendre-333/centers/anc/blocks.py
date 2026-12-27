"""Small exact checks for the proof about two rotating blocks.

Coefficients of field words have indices 0,...,36. Multiplication of
these words is cyclic convolution. Reduction modulo Phi_37 simply
identifies words differing by a constant. No numerical tolerances.
"""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError('run without Python optimization')


def center_test():
    # An Eisenstein integer is written x+y*w, where w*w=-1-w.
    def norm(a):
        x, y = a
        return x*x-x*y+y*y

    def edge(a, b):
        # conjugate(a) times b
        x, y = a
        u, v = b
        return (x-y)*u+y*v, x*v-y*u

    points = [(x, y) for x in range(-15, 16) for y in range(-15, 16)]
    small = [u for u in points if norm(u) <= 167 and not any(x % 3 for x in u)]
    third = [w for w in points if norm(w) <= 34 and norm(w) % 3 == 1]
    count = 0
    for u, v in product(small, repeat=2):
        n = norm(u) + norm(v)
        if not 133 <= n <= 166:
            continue
        a, b = edge(u, v)
        for w in third:
            if n+norm(w) > 167:
                continue
            count += 1
            c, d = edge(v, w)
            e, f = edge(w, u)
            # w^2 times c+d*w has coordinates (d-c,-c).
            assert (a+d-c+e, b-c+f) != (0, 0)
    assert count == 34344
    return count


def mod(a):
    return tuple(x % 3 for x in a)


def star(a):
    return a[:1] + a[:0:-1]


def diff(a, b):
    return mod(x-y for x, y in zip(a, b))


def mul(a, b):
    # Only coefficients constant on the twelve noncentral orbits occur.
    c = [0]*37
    terms = [(i, x) for i, x in enumerate(a) if x]
    for k in range(13):
        s = (1 << k) % 37 if k < 12 else 0
        val = sum(x*b[s-i] for i, x in terms) % 3
        for t in (1, 10, 26):
            c[s*t % 37] = val
    return tuple(c)


def zero(a):
    return all(x == a[0] for x in a)


def degree(a):
    """Degree of gcd(a,1+T+...+T^36) in F_3[T]."""
    f, g = [1]*37, list(a)
    while True:
        while g and not g[-1]:
            g.pop()
        if not g:
            return len(f)-1
        for i in reversed(range(len(g)-1, len(f))):
            m = f[i]*g[-1] % 3
            if m:
                for j, x in enumerate(reversed(g)):
                    f[i-j] = (f[i-j]-m*x) % 3
        f, g = g, f[:len(g)-1]


def make(t, data):
    a = [0]*37
    a[0] = t
    for k, value in data:
        for h in (1, 10, 26):
            a[(1 << k)*h % 37] = value % 3
    return tuple(a)


def inverse(a):
    # Fixed by the sixth Frobenius power at each primitive root.
    b = make(1, [])
    for bit in bin(3**6-2)[2:]:
        b = mul(b, b)
        if bit == '1':
            b = mul(b, a)
    assert zero(diff(mul(a, b), make(1, [])))
    return b


def residue_test():
    words = {}
    for code in range(1, 1 << 12):
        a = make(1, ((i, -1 if code >> i & 1 else 1) for i in range(12)))
        if degree(a):
            words[code] = a
    assert sorted(words) == [1365, 2730]
    possible = []
    for j in range(12):
        for s in ((1, -1) if j else (0,)):
            d = make(0, [(0, 1)] + ([(j, s)] if j else []))
            assert degree(d) == 0
            for code, z in words.items():
                if mul(star(z), d) == mul(star(d), z):
                    possible.append((j, s, code, d, z))
    assert [p[:3] for p in possible] == [
        (2, 1, 1365), (4, -1, 1365), (6, 1, 1365),
        (6, 1, 2730), (8, -1, 1365), (10, 1, 1365)]
    totals = []
    for j, s, code, d, z in possible:
        div = mul(d, inverse(star(d)))
        count = passed = 0
        for n in (1, 2, 3):
            for support in combinations(range(12), n):
                for signs in product((1, -1), repeat=n):
                    y = make(0, zip(support, signs))
                    count += 1
                    if not zero(mul(mul(z, y), diff(y, z))):
                        continue
                    xx = mul(star(y), div)
                    for t in range(3):
                        x = mod(u+t for u in xx)
                        assert mul(star(d), x) == mul(star(y), d)
                        if not zero(mul(z, diff(x, y))):
                            continue
                        passed += 1
                        assert sum(v != 0 for v in x) + 3*n not in (19, 21)
        assert count == 2048
        totals.append(passed)
    assert totals == [6]*6
    return totals


def bounds():
    # e is the sum of the two squared lengths at one.
    mins = {}
    for m in range(19, 75):
        for n in range(max(0, 56-m), 38):
            if n % 3 == 2:
                continue
            for e in range(168):
                if 8*37*n >= 17*(37*m-e):
                    mins[m, n] = e
                    break
    assert mins == {(19, 37): 59, (20, 36): 114, (20, 37): 96,
                    (21, 36): 151, (21, 37): 133}
    return mins


if __name__ == '__main__':
    print('Trace bounds', bounds(), flush=True)
    print('Tests at one', center_test(), flush=True)
    print('Residue tests before the support condition', residue_test(), flush=True)
