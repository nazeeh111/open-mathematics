"""Exact four-site obstruction for a position-weighted double row.

Python 3.10+, standard library. Run with assertions enabled. See POSITION.md.
All arithmetic below is integral. Transfer matrices act on columns.
"""
from functools import cache
from itertools import product
from math import gcd

S = (-1, 0, 1)
AUX = list(product(S, repeat=2))
ZERO = (0, 0)
SECTORS = [[t for t in product(S, repeat=4) if sum(t) == d] for d in (0, 1)]
WORDS = SECTORS[0] + SECTORS[1]
SIZE = len(WORDS)
PAIRS = [(j, i) for j, y in enumerate(WORDS) for i, x in enumerate(WORDS)
         if sum(y) >= sum(x)]
# (derivative's charge, auxiliary output, auxiliary input, site output, site input).
SLOTS = [(m, a, b, j, i) for m in (0, 1) for a, b in product(AUX, repeat=2)
         for j, i in product(S, repeat=2) if sum(a)-sum(b)+j-i == m]
ENDS = [(name, t) for name, charge in [('L', 0), ('R', 0), ('M', 1), ('N', -1)]
        for t in AUX if sum(t) == charge]
INDEX = {key: k for k, key in enumerate(SLOTS + ENDS)}


def data(z, q, mod):
    """Clear the denominators. z = exp(i*pi/8), q = exp(i*delta)."""
    def sine(j, k):
        # Twice sin(j*pi/8 + k*delta), written without fractions.
        return -z**4 * (pow(z, j, mod)*pow(q, k, mod)
                        - pow(z, -j, mod)*pow(q, -k, mod)) % mod

    s = z*z % mod
    t = pow(s, -1, mod)

    def single(k):
        a = sine(2, 0)*sine(2, -k)
        h = sine(2, 0)*sine(1, k)
        v = sine(2, -k)*sine(1, k)
        c = sine(2, -k)*sine(1, -k)
        d = sine(1, k)*sine(0, k)
        e = sine(3, k)*sine(4, k)
        r = {}

        def block(keys, matrix):
            for out, row in zip(keys, matrix, strict=True):
                for inp, val in zip(keys, row, strict=True):
                    r[out, inp] = val % mod

        for b in (-1, 1):
            block([(b, b)], [[c]])
            block([(b, 0), (0, b)], [[v, a], [a, v]])
        block([(1, -1), ZERO, (-1, 1)],
              [[d, h*t, c+d*t*t], [h*s, e, h*t], [c+d*s*s, h*s, d]])
        return r

    above, below = single(1), single(-1)
    # Commute gates on disjoint spaces to place both rows at each site.
    C = {(a, b, j, i): sum(above.get(((a[0], j), (b[0], u)), 0)
                             * below.get(((a[1], u), (b[1], i)), 0)
                             for u in S) % mod
         for m, a, b, j, i in SLOTS if not m}

    def end(k):
        return {a: (sine(3, k) if a == ZERO else
                    -pow(s, a[0], mod)*sine(0, k) % mod if sum(a) == 0 else 0)
                for a in AUX}

    return C, {'L': end(-1), 'R': end(1),
               'M': {a: sine(3, 2) if sum(a) == 1 else 0 for a in AUX},
               'N': dict.fromkeys(AUX, 0)}


def network(inputs, mod, gradients=False):
    """Prefix/suffix contractions. Every legal slot is varied even at zero."""
    C, caps = inputs
    wires = {(j, i): [(a, b, val) for (a, b, x, y), val in C.items()
                      if x == j and y == i and val] for j, i in product(S, repeat=2)}

    @cache
    def prefix(p):
        if not p:
            return caps['L']
        vec = prefix(p[:-1])
        out = dict.fromkeys(AUX, 0)
        for a, b, val in wires[p[-1]]:
            out[b] += vec[a]*val
        return {b: val % mod for b, val in out.items()}

    @cache
    def suffix(p, name):
        if not p:
            return caps[name]
        vec = suffix(p[1:], name)
        out = dict.fromkeys(AUX, 0)
        for a, b, val in wires[p[0]]:
            out[a] += vec[b]*val
        return {a: val % mod for a, val in out.items()}

    T = [[0]*SIZE for _ in WORDS]
    J = {}
    for row, col in PAIRS:
        y, x = WORDS[row], WORDS[col]
        marked = sum(y) - sum(x)
        right = 'M' if marked else 'R'
        word = tuple(zip(y, x))
        T[row][col] = sum(prefix(word)[a]*caps[right][a] for a in AUX) % mod
        if not gradients:
            continue
        g = {}
        for name, a in ENDS:
            if name == 'L':
                g[INDEX[name, a]] = suffix(word, right)[a]
            elif name == right:
                g[INDEX[name, a]] = prefix(word)[a]
            elif name == 'N' and marked:
                g[INDEX[name, a]] = suffix(word, 'R')[a]
        for k, (j, i) in enumerate(word):
            for m in range(marked+1):
                back = suffix(word[k+1:], 'R' if m else right)
                for a, va in prefix(word[:k]).items():
                    for b, vb in back.items():
                        if va and vb:
                            addr = INDEX[m, a, b, j, i]
                            g[addr] = g.get(addr, 0) + va*vb
        J[row, col] = {k: v % mod for k, v in g.items() if v % mod}
    prefix.cache_clear()
    suffix.cache_clear()
    return T, J


def commutator(P, T, mod):
    return [sum(P[j][k]*T[k][i]-T[j][k]*P[k][i] for k in range(SIZE)) % mod
            for j, i in PAIRS]


def exact_identity():
    # All coefficients in Z[z]/(z^8+1) are bounded as in POSITION.md.
    base = 2**80
    mod = base**8+1
    assert 2*(6*16**8*2)**2 < base//2
    P, _ = network(data(base, 1, mod), mod)
    for q in range(1, 40):
        assert gcd(mod, q) == 1  # Also covers all positive point differences.
        T, _ = network(data(base, q, mod), mod)
        assert not any(commutator(P, T, mod))
    print('Unweighted identity verified for all nonzero q at width 4.', flush=True)


def directions(z, q, p):
    """Auxiliary basis changes, two rescalings, and the spectral derivative."""
    C, end = data(z, q, p)
    result = []
    for m in (0, 1):
        for x, y in product(AUX, repeat=2):
            if sum(x)-sum(y) != m:
                continue
            col = {}
            for h, a, b, j, i in SLOTS:
                if h == m:
                    col[h, a, b, j, i] = ((a == x)*C.get((y, b, j, i), 0)
                                           - (b == y)*C.get((a, x, j, i), 0))
            if m:
                col['M', x] = end['R'][y]
                col['N', y] = -end['L'][x]
            else:
                col['R', x] = end['R'][y]
                col['M', x] = end['M'][y]
                col['L', y] = -end['L'][x]
            result.append([col.get(key, 0) % p for key in INDEX])
    result.append([C.get(key[1:], 0) if key[0] == 0 else 0 for key in INDEX])
    result.append([end['L'][key[1]] if key[0] == 'L' else 0 for key in INDEX])

    def coords(r):
        tensor, caps = data(z, r, p*p)
        return [tensor.get(key[1:], 0) if len(key) == 5 else caps[key[0]][key[1]]
                for key in INDEX]

    # The marked local tensor, like the left marker, vanishes identically.
    # f(q+p)-f(q) = p f'(q) modulo p^2. Hold the integer lift of z fixed.
    delta = [a-b for a, b in zip(coords(q+p), coords(q), strict=True)]
    assert all(x % p == 0 for x in delta)
    result.append([x//p % p for x in delta])
    return result


def rank(rows, p):
    pivots = {}
    for raw in rows:
        row = list(raw)
        for j, x in enumerate(row):
            if x == 0:
                continue
            if j not in pivots:
                inv = pow(x, -1, p)
                pivots[j] = [v*inv % p for v in row]
                break
            other = pivots[j]
            for i in range(j, len(row)):
                row[i] = (row[i]-x*other[i]) % p
    return len(pivots)


def certificate(p):
    z = next(x for x in range(2, p) if pow(x, 8, p) == p-1)
    q = (24+7*z**4)*pow(25, -1, p) % p
    assert q and pow(q, p-1, p) == 1
    physical = data(z, 1, p)
    P, _ = network(physical, p)
    # A marker in row B traverses one further row. Subsequent pairs cost w^2.
    physical[1]['M'][1, 0] = 0
    deriv, _ = network(physical, p)
    for j, i in PAIRS:
        if sum(WORDS[j]) == sum(WORDS[i]):
            deriv[j][i] = 2*sum(WORDS[i])*P[j][i] % p
    inputs = data(z, q, p)
    T, jacobian = network(inputs, p, True)
    assert not any(commutator(P, T, p))
    target = commutator(T, deriv, p)
    equations = []
    for j, i in PAIRS:
        row = [0]*len(INDEX)
        for k in range(SIZE):
            for a, v in jacobian.get((k, i), {}).items():
                row[a] += P[j][k]*v
            for a, v in jacobian.get((j, k), {}).items():
                row[a] -= v*P[k][i]
        equations.append([v % p for v in row])
    # Positive control. Counting every insertion equally gives compatible data.
    count = [[v if sum(WORDS[j]) > sum(WORDS[i]) else 0 for i, v in enumerate(row)]
             for j, row in enumerate(P)]
    mark = [(INDEX['M', a], v) for a, v in inputs[1]['M'].items() if v]
    assert [sum(row[k]*v for k, v in mark) % p for row in equations] == commutator(T, count, p)
    K = directions(z, q, p)
    assert len(K) == 38 and rank(K, p) == 38
    for vec in K:
        active = [(k, v) for k, v in enumerate(vec) if v]
        assert all(sum(row[k]*v for k, v in active) % p == 0 for row in equations)
    augmented = [row+[b] for row, b in zip(equations, target, strict=True)]
    ranks = rank(equations, p), rank(augmented, p)
    print(f'F_{p}, z={z}, q={q}. 38 independent kernel vectors. Ranks {ranks}.')
    assert ranks == (239, 240)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    assert list(map(len, SECTORS)) == [19, 16] and len(PAIRS) == 921
    assert len(SLOTS) == 267 and len(INDEX) == 277
    exact_identity()
    for prime in (193, 241):
        certificate(prime)
