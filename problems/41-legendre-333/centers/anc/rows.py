"""Independent multiplicative subgroup, row and profile checks, in integers."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from math import gcd

if not __debug__:
    raise RuntimeError('use Python without -O')

# Even-weight length-37 words are a field under cyclic convolution over F_2.
FULL = (1 << 37) - 1
ONE = FULL ^ 1


def times(x, y):
    a = 0
    while y:
        bit = y & -y
        a ^= x << (bit.bit_length() - 1)
        y -= bit
    return (a & FULL) ^ (a >> 37)


def power(x, n):
    z = ONE
    while n:
        if n & 1:
            z = times(x, z)
        x = times(x, x)
        n >>= 1
    return z


def field():
    assert len({pow(2, i, 37) for i in range(36)}) == 36
    assert [pow(2, i, 37) for i in (18, 24)] == [36, 10]
    order = 63 * (2**18 + 1)
    assert order == 3**2 * 5 * 7 * 13 * 37 * 109
    assert order * 4161 == 2**36 - 1
    g = 46633285149
    assert g.bit_count() % 2 == 0 and power(g, order) == ONE
    assert all(power(g, order // p) != ONE for p in (3, 5, 7, 13, 37, 109))
    # The subgroup of order 37 consists of translations.
    assert {power(g, i * (order // 37)) for i in range(37)} == {
        FULL ^ (1 << j) for j in range(37)}
    counts = Counter()
    fixed, partial = set(), set()
    w = ONE
    for _ in range(order // 37):
        def c(j):
            return (w & ((w >> j) | (w << (37 - j)))).bit_count()
        m = 0
        for j in range(1, 19):
            m = gcd(m, c(j) - c(10 * j % 37))
            if m == 2:  # even by the field condition
                break
        counts[m] += 1
        if m in (0, 4):
            x = w if w.bit_count() <= 18 else w ^ FULL
            k = sum(i for i in range(37) if x >> i & 1)
            k = k * pow(x.bit_count(), -1, 37) % 37
            y = ((x >> k) | (x << (37 - k))) & FULL
            if m == 4:
                partial.add(y)
            else:
                assert all(((y >> j) ^ (y >> (10 * j % 37))) & 1 == 0 for j in range(37))
                fixed.add(y)
        w = times(w, g)
    assert counts == {2: 442080, 0: 4095, 4: 180}
    assert len(fixed) == 4095
    assert fixed == {mask(expand(x)) for x in range(8192)
                     if 1 <= mask(expand(x)).bit_count() <= 18}
    print('order three', sorted(counts.items()), flush=True)
    # The order-four implication fails. This minority support has center zero.
    x = 1972545
    a = [1 - 2 * (x >> j & 1) for j in range(37)]
    assert sum(i * z for i, z in enumerate(a)) % 37 == 0
    assert any(a[i] != a[6 * i % 37] for i in range(37))
    c = ac(a)
    assert all(c[i] == c[6 * i % 37] for i in range(37))
    assert len(partial) == 180
    return partial


def ac(x):
    return tuple(sum(a * b for a, b in zip(x, x[i:] + x[:i])) for i in range(len(x)))


def mask(x):
    return sum(1 << j for j, s in enumerate(x) if s == -1)


INDEX = [12] + [0] * 36
for j in range(36):
    INDEX[pow(2, j, 37)] = j % 12


def expand(x):
    return tuple(2 * (x >> i & 1) - 1 for i in INDEX)


def shapes():
    chi = [0] + [-1] * 36
    for i in range(1, 37):
        chi[i * i % 37] = 1
    goal = set()
    for a, t in product(range(37), (-1, 1)):
        goal.add(ac([chi[(j**3 + a) % 37] or t for j in range(37)]))
    assert len(goal) == 26
    rows = defaultdict(lambda: defaultdict(list))
    domains = defaultdict(set)
    for x in range(8192):
        u = expand(x)
        s = sum(u)
        if s <= 0:
            continue
        c = ac(u)
        if c not in goal:
            continue
        assert all(v % 4 == 1 for v in c)
        sig = tuple((c[1 << i] - 1) // 4 for i in range(6))
        rows[s][sig].append(x)
        domains[s].add(sum(i**3 * v for i, v in enumerate(u)) * pow(s, -1, 37) % 37)
    desc = [(s, len(p), sum(map(len, p.values())), len(domains[s]))
            for s, p in sorted(rows.items())]
    assert desc == [(1, 8, 14, 13), (7, 6, 24, 24), (11, 6, 24, 12), (13, 6, 12, 12)]
    for s, n in ((11, 2), (13, 1)):
        words = {expand(x) for arr in rows[s].values() for x in arr}
        orbits = set()
        for w in words:
            orb = {tuple(w[(j * a) % 37] for j in range(37)) for a in range(1, 37)}
            assert len(orb) == 12 and orb <= words
            orbits.add(min(orb))
        assert len(orbits) == n
    print('positive rows', desc, flush=True)
    return rows


SIGNS = [('111001010', '111100100'), ('000001001', '001011011'),
         ('011111111', '011111111')]
SUMS = [
    ((7, 7, -11, 7, -1, -1, 1, -7, -1), (7, 7, 1, -1, -13, 1, -1, 1, -1)),
    ((7, 7, -11, -1, -7, 7, -1, 1, -1), (7, 1, 1, 7, -1, -1, 1, -13, -1))]


def orbit(x, y):
    for d in (1, 2, 4):
        def dihedral(z):
            return {tuple(z[(a + d * u * j) % 9] for j in range(9))
                    for a, u in product(range(9), (1, -1))}
        for a, b in product(dihedral(x), dihedral(y)):
            yield a, b
            yield b, a


def signs():
    words = {x: ac(x) for x in product((-1, 1), repeat=9) if sum(x) % 6 == 1}
    good = {(x, y) for x, a in words.items() for y, b in words.items()
            if all((a[j] + b[j] + 2) % 3 == 0 for j in range(1, 5))}
    assert (len(words), len(good)) == (171, 1377)
    reps = []
    for pair, size in zip(SIGNS, (972, 324, 81)):
        a, b = [tuple(2 * int(i) - 1 for i in v) for v in pair]
        o = set(orbit(a, b))
        assert len(o) == size and o <= good
        good -= o
        reps.append((a, b))
    assert not good
    return reps


def complete(c):
    by_key = defaultdict(list)
    def rec(a, residual, room):
        i = len(a)
        if room < 9 - i or residual**2 > room * (9 - i):
            return
        if i == 9:
            assert residual == 0
            by_key[ac(a)[:5]].append(a)
            return
        for t in (1, 7, -11, 13):
            rec(a + (c[i] * t,), residual - c[i] * t, room - t * t)
    rec((), 1, 585)
    return by_key


def histograms(rows, counts):
    # Split into a list of rows of sum 1 and a list of larger absolute sums.
    def choices(values):
        sets = [combinations_with_replacement(rows[s], counts[s]) for s in values]
        for groups in product(*sets):
            yield tuple(map(sum, zip(*(v for group in groups for v in group))))
    a = Counter(choices([1]))
    return sum(a[tuple(-5 - j for j in b)] for b in choices([7, 11, 13]))


def profiles():
    r = shapes()
    ab = Counter({1: 10, 7: 6, 11: 1, 13: 1})
    cd = Counter({1: 12, 7: 2, 11: 4})
    assert histograms(r, ab) == 516 and histograms(r, cd) == 0
    actual = []
    for i, (u, v) in enumerate(signs()):
        a, b = complete(u), complete(v)
        for key, w in a.items():
            target = tuple((594 if j == 0 else -74) - t for j, t in enumerate(key))
            for x, y in product(w, b.get(target, [])):
                assert i == 0
                h = Counter(map(abs, x + y))
                assert h in (ab, cd)
                if h == ab:
                    actual.append((x, y))
                else:
                    actual.append(None)
    assert len(actual) == 8 and actual.count(None) == 4
    reps = {min(orbit(*p)) for p in actual if p is not None}
    assert len(reps) == 2 and reps == {min(orbit(*p)) for p in SUMS}
    print('profiles', len(actual), 'orbits after zero shift', len(reps), flush=True)


if __name__ == '__main__':
    field()
    profiles()
