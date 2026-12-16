"""Standalone checks for the rank-descent extract, Python >= 3.10, one process."""
from collections import Counter
from functools import cache
from itertools import product
from time import process_time

start = process_time()


def canonical_pairs(A):
    """Bit i encodes a negative sign at i. Fix X0=Y0=Xmax=1 and Ymax=-1."""
    high = 1 << A[-1]
    mask = sum(1 << i for i in A)
    spans = [(j, (mask >> j) & mask) for j in range(1, A[-1])]
    inner = mask - high - 1
    plus = {}
    x = inner
    while True:
        # Distance d at lag j makes the signed sum equal to number of terms - 2d.
        sig = bytes((((x >> j) ^ x) & m).bit_count() for j, m in spans)
        plus.setdefault(sig, []).append(x)
        if not x:
            break
        x = (x - 1) & inner
    y = inner
    while True:
        sig = bytes((~(((y + high) >> j) ^ y) & m).bit_count() for j, m in spans)
        for x in plus.get(sig, ()):
            yield tuple(1 - 2 * ((x >> a) & 1) for a in A), tuple(
                1 - 2 * (((y + high) >> a) & 1) for a in A
            )
        if not y:
            break
        y = (y - 1) & inner


def from_signs(x, y):
    c = [(i + j) // 2 for i, j in zip(x, y)]
    e = [(i - j) // 2 for i, j in zip(x, y)]
    assert c[0] == e[-1] == 1
    return tuple(((a + v) // 2, (a - v) // 2, (b - u) // 2, (b + u) // 2)
                 for a, b, u, v in zip(c, e, reversed(c), reversed(e)))


def read_signs(U):
    c = [a + b for a, b, _, _ in U]
    e = [a + b for _, _, a, b in U]
    x = [a + b for a, b in zip(c, e)]
    y = [a - b for a, b in zip(c, e)]
    assert all(abs(i) == 1 for i in x + y) and from_signs(x, y) == U
    return x, y


def check_lags(U):
    x, y = read_signs(U)
    for j in range(1, len(U)):
        assert sum(x[i] * x[i + j] + y[i] * y[i + j]
                   for i in range(len(U) - j)) == 0


@cache
def matrices(A):
    return tuple(from_signs(x, y) for x, y in canonical_pairs(A))


def interval(n):
    return tuple(range(n))


def rot(s):
    return (1, -s, s, 1)


def mul(m, n):
    a, b, c, d = m
    u, v, w, x = n
    return (a*u + b*w, a*v + b*x, c*u + d*w, c*v + d*x)


def join(parts, signs):
    values = [(0, rot(0))]
    for (A, U), s in zip(parts, (0,) + tuple(signs), strict=True):
        assert len(A) == len(U)
        values = [(a + b, mul(mul(v, rot(s)), w))
                  for a, v in values for b, w in zip(A, U)]
    assert tuple(sorted(a for a, _ in values)) == interval(len(values))
    return tuple(v for _, v in sorted(values))


def tilings(n):
    """Generate independently. The smallest uncovered point must be a new summand."""
    def visit(A, B, covered):
        if len(covered) == n:
            if min(len(A), len(B)) >= 2:
                yield A, B
            return
        t = next(j for j in range(n) if j not in covered)
        for left in (True, False):
            block = {t + j for j in (B if left else A)}
            if max(block) < n and covered.isdisjoint(block):
                yield from visit(A + (t,) if left else A, B if left else B + (t,),
                                 covered | block)
    yield from visit((0,), (0,), {0})


def rank(M, p=0):
    # Fraction-free pivoting over Q. Reduce every row modulo p in positive characteristic.
    pivots = {}
    for raw in M:
        row = [x % p for x in raw] if p else list(raw)
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in pivots:
                pivots[j] = row
                break
            old = pivots[j]
            row = [old[j] * a - row[j] * b for a, b in zip(row, old)]
            if p:
                row = [x % p for x in row]
    return len(pivots)


def flat(U, A, B):
    return [[U[a+b][2*i+k] for b in B for k in (0, 1)] for a in A for i in (0, 1)]


def split_ranks(U, A, B):
    return tuple(rank([[U[a+b][0] + i*U[a+B[-1]-b][1] for b in B] for a in A], 5)
                 for i in (2, -2))


@cache
def params(U):
    x, y = read_signs(U)
    a = [(i + j) // 2 % 3 for i, j in zip(x, y)]
    b = [(i - j) // 2 % 3 for i, j in zip(x, y)]
    out = []
    delay = 0
    while len(a) > 1:
        assert (a[0], b[0], a[-1]) == (1, 0, 0)
        delay += 1
        t = b[1]
        if t:
            out.append((delay, 1 if t == 1 else -1))
            delay = 0
        u = pow(1 + t*t, -1, 3)
        a, b = ([(x + t*y) * u % 3 for x, y in zip(a, b[1:])],
                [(y - t*x) * u % 3 for x, y in zip(a, b[1:])])
    assert (a, b) == ([1], [0]) and not delay and out[-1][1] == 1
    return tuple(out)


@cache
def partitions(D, size):
    # Only consider partitions whose support-size product is exactly size.
    if not D:
        return ((),) if size == 1 else ()
    out = []
    subset = {0}
    for i, d in enumerate(D, 1):
        subset |= {j + d for j in subset}
        if len(subset) > size:
            break
        if size % len(subset):
            continue
        for rest in partitions(D[i:], size // len(subset)):
            out.append(((i, tuple(sorted(subset))),) + rest)
    return tuple(out)


def packed_chain(chunk, A):
    return tuple((A.index(d), 1 if i + 1 == len(chunk) else s)
                 for i, (d, s) in enumerate(chunk))


def check_partitions(U):
    chain = params(U)
    counter = Counter()
    for blocks in partitions(tuple(d for d, _ in chain), len(U)):
        if len(blocks) < 2:
            continue
        parts, signs, off = [], [], 0
        for k, A in blocks:
            want = packed_chain(chain[off:off+k], A)
            candidates = [V for V in matrices(A) if params(V) == want]
            assert len(candidates) == 1
            parts.append((A, candidates[0]))
            off += k
            signs.append(chain[off - 1][1])
        assert off == len(chain) and join(parts, signs[:-1]) == U
        counter[len(blocks)] += 1
    return counter


def test():
    # Artificial failure when the weight hypothesis is dropped. The conjugates
    # of [[1,1],[1,-1+i]] have ranks (1,2) over F5, and both have rank 2 over C.
    assert [rank([[1, 1], [1, -1 + i]], 5) for i in (2, -2)] == [1, 2]
    print('n  ordered  tilings  tested(T)  rank<=3  partitions by number of blocks')
    probes, spectrum, split = {}, Counter(), Counter()
    for n in range(4, 21, 2):
        allrows = matrices(interval(n))
        assert len(set(allrows)) == len(allrows)
        parts = Counter()
        for U in allrows:
            check_lags(U)
            parts.update(check_partitions(U))
        til = tuple(tilings(n))
        matches = 0
        for A, B in til:
            predicted = {join(((A, V), (B, W)), (s,)): (V, W, s)
                         for V, W, s in product(matrices(A), matrices(B), (1, -1))}
            assert 8 * len(predicted) == (8 * len(matrices(A))) * (8 * len(matrices(B))) // 4
            assert predicted.keys() <= set(allrows)
            for U in allrows:
                T = flat(U, A, B)
                rr = tuple(rank(T, p) for p in (0, 3, 5, 13))
                r5 = split_ranks(U, A, B)
                assert sum(r5) == rr[2]
                spectrum[rr] += 1
                split[r5] += 1
                if U in predicted:
                    matches += 1
                    assert rr == (2, 2, 2, 2) and rank(T, 2) == 1
                    V, W, sign = predicted[U]
                    assert U[A[-1]][2] == sign
                    L = tuple((U[a][0], U[a+B[-1]][1], U[a][2], U[a+B[-1]][3]) for a in A)
                    K = tuple(U[b][:2] + U[A[-1]+b][2:] for b in B)
                    assert L == tuple(mul(v, rot(sign)) for v in V)
                    assert K == tuple(mul(rot(sign), w) for w in W)
                else:
                    assert min(rr) >= 4
                    if n == 4 and 'rank4' not in probes:
                        probes['rank4'] = (A, B, read_signs(U), rr)
                if r5[0] != r5[1] and 'split' not in probes:
                    probes['split'] = (A, B, read_signs(U), rr, r5)
                if n == 20 and len(A) == 10 and not matrices(A):
                    probes['sparse'] = (A, B, 8*len(matrices(A)), 8*len(matrices(interval(10))))
        print(n, 8 * len(allrows), len(til), len(allrows)*len(til), matches, dict(parts))
    print('rational, 3, 5, 13:', dict(spectrum))
    print('conjugate ranks mod 5:', dict(split))
    print('probes', probes)
    assert 'rank4' in probes and 'sparse' in probes

    # Two non-dyadic blocks with repeated subset sums, and a gap at place 10.
    U = matrices(interval(10))[0]
    V = matrices(interval(10))[-1]
    W = matrices(interval(2))[0]
    A, B, C = interval(10), tuple(range(0, 200, 20)), (0, 10)
    all_sites = tuple(sorted(a + b for a in A for b in B))
    full = join(((A, U), (B, V), (C, W)), (-1, 1))
    packed = join(((A, U), (tuple(range(0, 100, 10)), V)), (-1,))
    packed_suffix = join(((tuple(range(0, 20, 2)), V), ((0, 1), W)), (1,))
    for Z in (full, packed, packed_suffix):
        check_lags(Z)
    chain = params(full)
    k, l = len(params(U)), len(params(V))
    assert 2**k > len(A) and 2**l > len(B)
    assert len(chain) == k + l + 1
    assert [d for d, s in chain] == [d for d, s in params(U)] + [20*d for d, s in params(V)] + [10]
    assert params(packed) == packed_chain(chain[:-1], all_sites)
    assert params(packed_suffix) == packed_chain(chain[k:], tuple(range(0, 200, 10)))
    assert params(U) == packed_chain(chain[:k], A)
    assert params(V) == packed_chain(chain[k:k+l], B)
    assert params(W) == packed_chain(chain[-1:], C)
    assert tuple(rank(flat(full, all_sites, C), p) for p in (0, 3, 5, 13)) == (2, 2, 2, 2)
    print('building rows:', read_signs(U), read_signs(V), read_signs(W))
    print('length 200:', chain)
    print('packed 100:', params(packed))
    print('packed 20:', params(packed_suffix))
    print('CPU seconds:', round(process_time() - start, 3))


if __name__ == '__main__':
    test()
