"""Direct checks for the displaced-support theorem.  Python 3.10+, no packages."""
from collections import Counter
from itertools import product
from math import gcd


def bit(j):
    return 1 << j


def reflect(p, d):
    return int(f'{p:0{d+1}b}'[::-1], 2)


def product2(a, b):
    p = 0
    while b:
        p ^= a << ((b & -b).bit_length() - 1)
        b &= b - 1
    return p


def quotient(a, b):
    assert b
    c = 0
    while a.bit_length() >= b.bit_length():
        j = a.bit_length() - b.bit_length()
        a ^= b << j
        c ^= bit(j)
    return c, a


def solve(p, d):
    """By the Euclidean algorithm, without using the periodic word."""
    a, b = p, reflect(p, d)
    u, v = 0, bit(d)
    while b:
        q, r = quotient(a, b)
        a, b = b, r
        u, v = v, u ^ product2(q, v)
    if a != 1:
        return None
    q = quotient(u, p)[1]
    r = p ^ q
    assert (q & 1) and q < bit(d) and not (r & 1)
    assert product2(q, reflect(q, d)) ^ product2(r, reflect(r, d)) == bit(d)
    return q, r


def direct(limit):
    """Enumerate all pairs with distinct extreme rows at fixed displacement."""
    total = success = 0
    for d in range(2, limit+1):
        for i in range(1, d):
            p = bit(d) + bit(i) + 1
            found = []
            for a in range(1, bit(d), 2):
                b = p ^ a
                total += 1
                if all(((a & (a >> k)).bit_count() + (b & (b >> k)).bit_count()) % 2 == 0
                       for k in range(1, d+1)):
                    found.append((a, b))
            z = solve(p, d)
            assert found == ([] if z is None else [z])
            success += len(found)
    print('Direct support tests', total, 'solutions', success)


def supports(d, i):
    """Two-arc formula with dilation restored."""
    c = gcd(d, i)
    k, n = i // c, d // c
    l = n - 2*k
    if l % 3 == 0:
        return None
    H = [0]*l
    for b in range(l):
        H[b*k % l] = int((b+l) % 3 != 0)
    assert H[0] == 1 and all(H[j] == H[-j] for j in range(l))
    assert all((H[j] + H[(j+k) % l] + H[(j-k) % l]) % 2 == (j == 0)
               for j in range(l))
    r = sum(bit(c*j) for j in range(1, n+1) if H[(j if j <= k else n-j) % l])
    q = r ^ 1 ^ bit(i) ^ bit(d)
    h = ((r & -r).bit_length()-1) // c
    m = r.bit_count() + q.bit_count()
    f = sum(H[j % l] for j in range(1, k))
    e = 2*f-k+1
    assert e >= 0 and h in (1, 2)
    assert q.bit_length()-1 == c*(n-h)
    assert m == 4*f+2*sum(H)+3
    assert m-(n-h) == 2*e+h+2*sum(H)+1-l
    if l != 1:
        w = 0
        while H[(h+w) % l]:
            w += 1
        assert w <= (l//3 if h == 1 else 2*sum(H)+1-l)
    return q, r


def placements(q, r):
    """All orders, orientations and placements. Count the four summands literally."""
    m = q.bit_count()+r.bit_count()
    N, L = 2*m-1, q.bit_length()-1
    b = r // (r & -r)
    assert b.bit_length() == q.bit_length()
    for a, c in ((q, b), (b, q)):
        for x, y in product({a, reflect(a, L)}, {c, reflect(c, L)}):
            if N-L <= 1:
                continue
            ar, br = reflect(x, L), reflect(y, L)
            for s in range(1, N-L):
                t = N-L-s
                if (x | (y << s) | (br << t) | (ar << (N-L))) == bit(N+1)-1:
                    yield m, s, t


def formulas(limit):
    cases = units = 0
    results = Counter()
    for d in range(2, limit+1):
        for i in range(1, d//2+1):
            cases += 1
            want = solve(1 | bit(i) | bit(d), d)
            assert want == supports(d, i)
            if want:
                units += 1
                for m, s, t in placements(*want):
                    results[m, d, i, min(s, t), max(s, t)] += 1
    assert set(results) == {(5, 3, 1, 3, 4), (5, 4, 1, 3, 4),
                            (5, 9, 3, 1, 2), (5, 12, 3, 1, 2)}
    print('Trinomials', cases, 'coprime', units, 'placements', sorted(results.items()))


def dilation_check():
    # All-even selectors are impossible at odd half-lengths, including
    # dilations divisible by four.  Check divisibility and the nonzero
    # remainder of the monomial without enumerating any row signs.
    trials = 0
    for m in range(3, 256, 2):
        N = 2*m-1
        evens = sum(bit(j) for j in range(0, N+1, 2))
        assert quotient(bit(N+1)-1, evens) == (3, 0)
        assert quotient(bit(N), evens)[1] != 0
        for c in (2, 4):
            for L in range(0, N-1, c):
                for s in range(1, N-L):
                    t = N-L-s
                    # All sites in A, B and their reflections are even.
                    # A+z^s B or A+z^t B# is supported only at even sites.
                    assert s % 2 != t % 2
                    trials += 1
    print('Even dilation placements checked', trials)


def golay(x, y):
    assert len(x) == len(y) and set(x+y) <= {-1, 1}
    return all(sum(x[i]*x[i+k]+y[i]*y[i+k] for i in range(len(x)-k)) == 0
               for k in range(1, len(x)))


def distance(a, b, h):
    return len(a ^ {i+h for i in b})


def test(x, y):
    n = len(x)
    c = [(u+v)//2 for u, v in zip(x, y)]
    e = [(u-v)//2 for u, v in zip(x, y)]
    p = [u-v for u, v in zip(c, e[::-1])]
    q = [v+u for v, u in zip(e, c[::-1])]
    assert all(z in (0, 2, -2) for z in p+q)
    p, q = [z//2 for z in p], [z//2 for z in q]
    if not p[0]:
        if q[0]:
            p, q = q, p
        else:
            p, q = p[::-1], q[::-1]
            if not p[0]:
                p, q = q, p
    assert p[0] and not q[0]
    def sites(v):
        return {j for j, x in enumerate(v) if x}
    a = sites(p)
    b = {j-min(sites(q)) for j in sites(q)}
    found = set()
    for v in (b, {max(b)-j for j in b}):
        for h in range(-n, n+1):
            k = distance(a, v, h)
            if k == 3 and h != 0:
                assert n == 10
                found.add(3)
            if k in (0, 2):
                assert v == a or v == {max(a)-j for j in a}
                found.add(k)
    if found & {0, 2}:
        if b != a:
            q = q[::-1]
        c = [a+b for a, b in zip(p, q[::-1])]
        e = [b-a for b, a in zip(q, p[::-1])]
        s = min(sites(e))
        assert n % (2*s) == 0
        assert sites(c) == {i for i in range(n) if (i//s) % 2 == 0}
        assert golay([u for u in c if u], [v for v in e if v])
    return found


def signed():
    a, b = [1, 1, -1]+[0]*7, [0, 0, 0, 1, 0, 1]+[0]*4
    c = [u+v for u, v in zip(a, b[::-1])]
    e = [v-u for u, v in zip(a[::-1], b)]
    x = [u+v for u, v in zip(c, e)]
    y = [u-v for u, v in zip(c, e)]
    assert golay(x, y) and 3 in test(x, y)
    print('Witness at 10', x, y)
    for n, expected in [(4, 32), (6, 0), (8, 192), (10, 128)]:
        rows = list(product((-1, 1), repeat=n))
        checks = Counter()
        # Index by exact ordinary autocorrelations of the first row.
        values = {}
        for x in rows:
            score = tuple(sum(u*v for u, v in zip(x, x[k:])) for k in range(1, n))
            values.setdefault(score, []).append(x)
        pairs = 0
        for score, first in values.items():
            for x, y in product(first, values.get(tuple(-v for v in score), [])):
                assert golay(x, y)
                pairs += 1
                checks.update(test(x, y))
        print('Length', n, 'ordered pairs', pairs, 'distances attained', dict(checks))
        assert pairs == expected


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    direct(14)
    formulas(128)
    dilation_check()
    signed()
