"""Exact finite checks for the array and redistribution lemmas.

First use two variables, multiplicity 4 and F_8. Independent evaluations,
line constraints and linear erasure repair are compared by Gaussian
elimination. A separate redistribution fixture uses F_64 and 16 vertices.
These small examples do not stand in for the asymptotic construction.
"""
from functools import lru_cache
from itertools import combinations, product
from math import comb
import sys

from learn import require, save


# F_8 = F_2[z]/(z^3+z+1). Pack a row in disjoint 3-bit lanes.
K = tuple(range(8))
grid = tuple(product(K, repeat=2))
jets = tuple((i-j, j) for i in range(4) for j in range(i+1))
address = {(x, a): 10*i+j for i, x in enumerate(grid) for j, a in enumerate(jets)}
msb = sum(4 << (3*i) for i in range(len(address)))


def scale(v, c):
    u = 0
    while c:
        if c & 1:
            u ^= v
        hi = v & msb
        v = ((v ^ hi) << 1) ^ (hi >> 1) ^ (hi >> 2)
        c >>= 1
    return u


def power(v, n):
    u = 1
    for _ in range(n):
        u = scale(u, v)
    return u


def inv(c):
    require(0 < c < 8)
    a = power(c, 6)
    require(scale(a, c) == 1)
    return a


def lincomb(pairs):
    v = 0
    for c, x in pairs:
        v ^= scale(x, c)
    return v


class Basis:
    def __init__(self):
        self.pivots = {}

    def reduce(self, v):
        while v:
            i = (v.bit_length()-1)//3
            if i not in self.pivots:
                break
            v ^= scale(self.pivots[i], v >> (3*i))
        return v

    def insert(self, v):
        v = self.reduce(v)
        if v:
            i = (v.bit_length()-1)//3
            self.pivots[i] = scale(v, inv(v >> (3*i)))

    def rank(self):
        return len(self.pivots)


def symbol(x, a):
    return 1 << (3*address[x, a])


def monomial(i, j):
    """Evaluate all Hasse coefficients of X^i Y^j."""
    ans = 0
    for (x, y), (u, v) in address:
        if (comb(i, u) * comb(j, v)) & 1:
            c = scale(power(x, i-u), power(y, j-v))
            ans |= c << (3*address[(x, y), (u, v)])
    return ans


def line(x, v, a):
    return (x[0] ^ scale(v[0], a), x[1] ^ scale(v[1], a))


@lru_cache(None)
def direction(x, v, i):
    return lincomb((scale(power(v[0], i-j), power(v[1], j)), symbol(x, (i-j, j)))
                   for j in range(i+1))


@lru_cache(None)
def lagrange(points, u):
    # Coefficients of the Lagrange basis polynomial at u.
    p = [1]
    for a in points:
        if a != u:
            old = p
            p = [0] * (len(old)+1)
            for i, c in enumerate(old):
                p[i] ^= scale(a, c)
                p[i+1] ^= c
            p = [scale(c, inv(a ^ u)) for c in p]
    return p


@lru_cache(None)
def instruction(data, target, i):
    # Hermite interpolation from 4 points with 4 values apiece.
    # L_u^4 has no derivatives of orders 1,2,3 in characteristic 2.
    for_all = []
    for u in data:
        L = lagrange(data, u)
        a = power(lincomb((c, power(target, j)) for j, c in enumerate(L)), 4)
        for d in range(i, 4):
            if comb(d, i) & 1:
                c = scale(a, power(target ^ u, d-i))
                if c:
                    for_all.append((u, d, c))
    return for_all


def predict(x, v, data, target, i):
    return lincomb((c, direction(line(x, v, u), v, d))
                   for u, d, c in instruction(data, target, i))


def constraints():
    for v in [(1, a) for a in K] + [(0, 1)]:
        for c in K:
            origin = (0, c) if v[0] else (c, 0)
            for u, i in product(K[4:], range(4)):
                yield (direction(line(origin, v, u), v, i)
                       ^ predict(origin, v, K[:4], u, i))


def evaluate_form(form, rows):
    ans = 0
    while form:
        i = (form.bit_length()-1)//3
        c = form >> (3*i)
        form ^= c << (3*i)
        ans ^= scale(rows[i], c)
    return ans


def transpose(words):
    rows = [0]*len(address)
    for j, word in enumerate(words):
        while word:
            i = (word.bit_length()-1)//3
            c = word >> (3*i)
            word ^= c << (3*i)
            rows[i] |= c << (3*j)
    return rows


def patterns():
    for x in grid:
        yield {x}
    for d in (1, 2):
        for slopes in combinations(K, d):
            yield {(a, scale(a, b)) for b in slopes for a in K}
    yield set(grid[::5])


def directions_check():
    # The arithmetic is also tested at all possible values in F_8.
    for a, b, c in product(K, repeat=3):
        require(scale(a, b) == scale(b, a))
        require(scale(scale(a, b), c) == scale(a, scale(b, c)))
        require(scale(a, b ^ c) == scale(a, b) ^ scale(a, c))
    words = [monomial(k-j, j) for k in range(16) for j in range(k+1)]
    im = Basis()
    for word in words:
        im.insert(word)
    require(im.rank() == len(words) == 136, "polynomial injection")
    rows = transpose(words)
    dual = Basis()
    checks = 0
    for form in constraints():
        require(not evaluate_form(form, rows), "line checks must admit all low degrees")
        dual.insert(form)
        checks += 1
    require(checks == 1152 and dual.rank() <= len(address)-136)
    sets = points = repairs = max_touched = 0
    for erased in patterns():
        sets += 1
        lo = sum(7 * symbol(x, a) for x in erased for a in jets)
        for x in sorted(erased):
            points += 1
            data = {}
            for s in K:
                surv = tuple(u for u in K if line(x, (1, s), u) not in erased)
                if len(surv) >= 4:
                    data[s] = surv[:4]
            require(len(data) >= 4, "enough good directions")
            for i in range(4):
                slopes = tuple(data)[:i+1]
                evals = {s: predict(x, (1, s), data[s], 0, i) for s in slopes}
                for j in range(i+1):
                    repair = lincomb((lagrange(slopes, s)[j], evals[s]) for s in slopes)
                    require(not repair & lo, "read an erased symbol")
                    desired = symbol(x, (i-j, j))
                    require(not dual.reduce(desired ^ repair), "repair outside check span")
                    repairs += 1
                    # Counting whole field positions is an upper bound.
                    used = sum(bool((repair >> (30*h)) & ((1 << 30)-1)) for h in range(64))
                    max_touched = max(max_touched, used)
                    require(used <= 4*(i+1), "repair support")
    return dict(field=8, coordinates=len(address), polynomials=im.rank(), checks=checks,
                check_rank=dual.rank(), array_dimension=len(address)-dual.rank(),
                erasure_sets=sets, lost_points=points, repair_forms=repairs,
                max_points_in_form=max_touched)


# Separate example for the two evaluation codes, with all translations
# of four-bit words and the binary repetition code of length 96.
def mul64(x, y):
    p = 0
    while y:
        if y & 1:
            p ^= x
        y >>= 1
        x <<= 1
        if x & 64:
            x ^= 67   # X^6 + X + 1
    return p


@lru_cache(None)
def invert64(x):
    return next(y for y in range(1, 64) if mul64(x, y) == 1)


def values64(values, points, output):
    ans = []
    for z in output:
        y = 0
        for u, a in zip(points, values):
            if not a:
                continue
            for v in points:
                if v != u:
                    a = mul64(a, mul64(z ^ v, invert64(u ^ v)))
            y ^= a
        ans.append(y)
    return ans


def recover64(table, dim):
    good = [i for i, val in enumerate(table) if val is not None]
    if len(good) < dim:
        return None
    base = good[-dim:]
    return values64([table[i] for i in base], base, range(dim))


def edges():
    for x in range(1, 64):
        require(mul64(x, invert64(x)) == 1)
    # G=1, S=2. Use different messages on the 16 left vertices.
    vertices = range(16)
    raw = [[(3*i+13) % 64, (i*i+2*i+9) % 64] for i in vertices]
    left = [values64(row, (0, 1), vertices) for row in raw]
    right = [[left[y ^ port][port] for port in vertices] for y in vertices]
    enc = [values64(row, vertices, range(64)) for row in right]
    n = 16*64*96
    padded = 1 << (n-1).bit_length()
    # Each field coordinate has six groups of 16 identical bits.
    # Mark a symbol unavailable at 12 erased bits, even if it would
    # still be uniquely decodable from the rest.
    erasures = {(7, i): 16 for i in range(49)}
    for j in range(16):
        if j != 7:
            erasures[j, 1] = 12
    erasures[0, 2] = 11
    require(sum(erasures.values()) <= padded//128)
    for (y, j), count in erasures.items():
        if count >= 12:
            enc[y][j] = None
    back = [recover64(row, 16) for row in enc]
    require([j for j in vertices if back[j] is None] == [7], "one lost vertex")
    for j, row in enumerate(back):
        require(row is None or row == right[j])
    for i in vertices:
        ports = [None if back[i ^ a] is None else back[i ^ a][a] for a in vertices]
        require(recover64(ports, 2) == raw[i], "left recovery")
    return dict(field=64, vertices=16, degree=16, inner=96, raw=n, padded=padded,
                erased=sum(erasures.values()), lost_rights=1, restored_lefts=16)


if __name__ == "__main__":
    save(dict(array=directions_check(), amplification=edges()), "arrays.json", sys.argv[1:])
