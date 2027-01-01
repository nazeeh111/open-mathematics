"""Independent physical replay of clean-column records, including rejected mutations."""

if not __debug__:
    raise SystemExit("Run without -O.")

from collections import Counter
from itertools import groupby
from math import gcd
from random import Random

from clean_columns import encode, threshold, verify, _decode
from join_channels import join, records


def read(W, H, a, b, n, word, full, stats):
    """Recover endpoint phases, independently check geometric joins and clusters."""
    P, K = a * b, W * H - n * a * b
    seam, first, frames, last = _decode(W, H, a, b, n, word, True)
    D = threshold(H, a, b, K) // (K + 1) - 2 * P
    placement = set()

    def band(m, r, counts):
        return ((int(m == a), r),) * counts.get((m, r), 0)

    def wall(counts):
        return sum((band(m, r, counts) for m, r in counts), ())

    def link(old, new, left, right):
        events = join(old, new, a, b, left, right, stats)
        if full:
            active = old
            p = 0
            for x in range(left, right+1):
                if p < len(events) and events[p][0] == x:
                    active = events[p][2]
                    p += 1
                placement.update(records(active, a, b, x))

    prior, y = wall(first), 0
    expected = {}
    for residue, z, left, right in frames:
        d = len(z)
        x = y + D + 1
        x += (residue - x) % P
        if d > 1:
            stats['long clusters'] += 1

        def endpoint(counts):
            def key(m, r):
                return (r - seam[m] - 1) % m
            lower, upper = (), ()
            for m, r in sorted(counts, key=lambda v: (v[0], key(*v))):
                if key(m, r) < key(m, x):
                    lower += band(m, r, counts)
                if key(m, r) > key(m, x+d):
                    upper += band(m, r, counts)
            middle = sum((band(m, (x+j) % m, counts)
                          for j in range(d+1) for m in (a, b)), ())
            return lower + middle + upper

        l, r = endpoint(left), endpoint(right)
        link(prior, l, y, x-1)
        pairs = set(records(l, a, b, x-1)) | set(records(r, a, b, x+d))
        for j, want in enumerate(z):
            profile = [0] * H
            for start, low, w, h in pairs:
                if start <= x + j < start + w:
                    for v in range(low, low+h):
                        profile[v] += 1
            assert max(profile) <= 1 and profile.count(0) == want
            expected[x+j] = want
        if full:
            placement.update(pairs)
        prior, y = r, x + d
    link(prior, wall(last), y, W-1)
    assert sum(expected.values()) == K
    stats['realized certificates'] += 1
    if full:
        assert len(placement) == n
        board = [0] * W
        for x, y, w, h in placement:
            assert 0 <= x and x+w <= W and 0 <= y and y+h <= H
            assert (w, h) in ((a, b), (b, a))
            pattern = ((1 << h) - 1) << y
            for u in range(x, x+w):
                assert not board[u] & pattern
                board[u] |= pattern
        for u, mask in enumerate(board):
            assert H - mask.bit_count() == expected.get(u, 0)
        stats['whole boards'] += 1
        stats['whole tiles'] += n


def compress(p, heights):
    out = []
    for nonzero, block in groupby(enumerate(heights), key=lambda v: v[1] > 0):
        if nonzero:
            data = list(block)
            out.append((data[0][0] % p, [t for i, t in data]))
    return out


def random_inputs():
    rng = Random(391)
    for _ in range(22000):
        a = rng.randrange(2, 9)
        b = rng.randrange(a+1, 13)
        if gcd(a, b) != 1:
            continue
        w = rng.randrange(b, 2*a*b + 1)
        H = 0
        q = [0] * w
        geo = []
        for _ in range(rng.randrange(1, 7)):
            length, height = rng.choice(((a, b), (b, a)))
            count = w // length
            parts = sorted(rng.randrange(count+1) for i in range(w - count * length))
            ix = at = 0
            for j in range(count+1):
                while ix < len(parts) and parts[ix] == j:
                    q[at] += height
                    ix += 1
                    at += 1
                if j < count:
                    geo.append((at, H, length, height))
                    at += length
            assert at == w
            H += height
        assert sum(q) == H*w - a*b*len(geo)
        yield a, b, H, q


def manual():
    yield 2, 3, 5, [0, 0, 1, 0, 0]
    yield 2, 3, 11, [0] * 8 + [1] + [0] * 8
    yield 5, 7, 12, [7] + [0] * 45 + [7] * 3
    yield 9, 7, 139, [1 if u in (27, 54, 81, 108) else 0 for u in range(136)]
    yield 13, 17, 638, [1 if u in (169, 186, 237, 288, 339, 747, 798, 917)
                       else 0 for u in range(1087)]


def replay():
    stats = Counter()
    rng = Random(390)
    known = set()
    for samples in (manual(), random_inputs()):
        for a, b, H, q in samples:
            a, b = sorted((a, b))
            P = a * b
            K = sum(q)
            if K == 0 or any(len({x % m for x, k in enumerate(q) if k}) == m
                             for m in (a, b)):
                continue
            minimum = threshold(H, a, b, K)
            W = minimum + (len(q) - minimum) % P
            n, rem = divmod(W*H-K, P)
            assert rem == 0 and n > 0
            word = encode(a, b, K, compress(P, q))
            test = (W, H, a, b, n)
            if (test, word) in known or len(known) >= 720:
                continue
            known.add((test, word))
            assert verify(*test, word), (test, word, q)
            if K < a:
                stats['small waste'] += 1
            if K >= b:
                stats['waste at least b'] += 1
            if P <= H < 3*P:
                stats['one or two periods'] += 1
            e = 2**1200
            scaled = (H*e+1, W*e+3, b*e, a*e, n)
            assert verify(*scaled, word)
            stats['scaled accepted'] += 1
            full = stats['whole boards'] < 80 and n <= 32000
            read(*test, word, full, stats)
            for _ in range(3):
                j = rng.randrange(len(word))
                other = word[:j] + str(1-int(word[j])) + word[j+1:]
                if verify(*test, other):
                    stats['accepted mutations'] += 1
                    read(*test, other, False, stats)
                else:
                    stats['rejected mutations'] += 1
            for other in ('', None, '2', word[:-1], word+'0', word+word):
                assert not verify(*test, other)
                stats['rejected malformed'] += 1
    constant = "0100000101"
    for k in (2, 3, 5, 7, 20, 121, 257, 4096):
        a = 2**k+1
        b = a + 1
        p = a*b
        assert constant == encode(a, b, 1, [(0, [1])])
        for t in (1, 2):
            H = t*p + 1
            W = threshold(H, a, b, 1) + 1
            n = (W*H-1)//p
            assert verify(W, H, a, b, n, constant) == (t == 2)
            stats['constant words'] += 1
    print(dict(sorted(stats.items())))
    print('PASS')


if __name__ == '__main__':
    replay()
