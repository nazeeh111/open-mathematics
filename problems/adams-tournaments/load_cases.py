"""Count every reversal by ordered paths in the pair of 43-player tournaments."""
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product

if not __debug__:
    raise SystemExit("Use Python with assertions enabled")

# Integer polynomial evaluation. A coefficient counts a subset of the
# ordered words of one size on at most 43 letters. 43! < 2**192.
BITS = 192
X = 1 << BITS
B, C = -1, -2


def special(reverse=False):
    # 3 -> 2 -> 4, 3 -> 4. Vertices 0 and 1 are the tested pair.
    arcs = {(1, 0) if reverse else (0, 1), (0, 2), (2, 1),
            (1, 3), (1, 4), (3, 0), (4, 0), (3, 2), (2, 4), (3, 4)}
    return arcs


def fixture(p, w):
    """The residue-labelled parts B and C begin at 5 and 5+p."""
    assert w in (2, 3)
    n = 5 + 2*p
    sq = {i*i % p for i in range(1, p)}
    rows = [0]*n

    def setarc(i, j, yes=True):
        assert i != j and not ((rows[i] >> j | rows[j] >> i) & 1)
        if not yes:
            i, j = j, i
        rows[i] |= 1 << j

    for i, j in special():
        setarc(i, j)
    for i in range(p):
        b, c = 5+i, 5+p+i
        for r in range(5):
            forward = r >= 2 and (r != w or i in sq)
            setarc(r, b, forward)
            setarc(c, r, forward)
        for j in range(p):
            setarc(b, 5+p+j)
            if j > i:
                setarc(b, 5+j, (j-i) % p in sq)
                setarc(c, 5+p+j, (i-j) % p in sq)
    return tuple(rows)


def terms(w):
    """Break projected simple paths at their five possible special labels."""
    fixed = special()
    by_end = defaultdict(Counter)
    for h in range(6):
        for order in permutations(range(5), h):
            for gaps in product(((), (B,), (C,), (B, C)), repeat=h+1):
                word = [*gaps[0]]
                for x, part in zip(order, gaps[1:]):
                    word.extend((x, *part))
                if not word:
                    continue
                count = {B: 0, C: 0}
                # In B, a start after w belongs to S and an end before w
                # lies outside S. In C reverse the word and use B again.
                tests = {B: [0, 0], C: [0, 0]}
                ok = True
                for i, x in enumerate(word):
                    if x < 0:
                        count[x] += 1
                    if not i:
                        continue
                    u = word[i-1]
                    if u >= 0 and x >= 0:
                        ok = (u, x) in fixed
                    elif u >= 0 and x == B:
                        ok = u >= 2
                        if u == w:
                            tests[B][0] = count[B]
                    elif u >= 0 and x == C:
                        ok = u < 2 or u == w
                        if u == w:
                            tests[C][1] = count[C]
                    elif u == B and x >= 0:
                        ok = x < 2 or x == w
                        if x == w:
                            tests[B][1] = count[B]
                    elif u == C and x >= 0:
                        ok = x >= 2
                        if x == w:
                            tests[C][0] = count[C]
                    else:
                        assert (u, x) == (B, C)
                    if not ok:
                        break
                if not ok:
                    continue
                a = (count[B], *tests[B])
                z = count[C]
                c = (z, *(z+1-j if j else 0 for j in tests[C]))
                by_end[word[0], word[-1]][h, a, c] += 1
    return by_end


def encode(a):
    return sum(v << (BITS*i) for i, v in enumerate(a))


def decode(v, n):
    assert v >= 0 and v >> (BITS*(n+1)) == 0
    return tuple((v >> (BITS*i)) & (X-1) for i in range(n+1))


def block_function(p, data):
    sq = {i*i % p for i in range(1, p)}
    table = {}
    for line in data.splitlines():
        f, e, a, col, *sizes = map(int, line.split())
        assert len(sizes) == p and min(sizes) >= 0
        assert (f, e, a, col) not in table
        table[f, e, a, col] = encode([0, *sizes])
    assert len(table) == 3*p*22

    @cache
    def read(a, start_test, end_test, f=None, e=None):
        if not a:
            assert not (start_test or end_test) and f is None and e is None
            return 1
        assert 0 <= start_test <= a <= 4 and 0 <= end_test <= a
        if f is None:
            return sum(read(a, start_test, end_test, i, e) for i in range(p))
        if e is None:
            return sum(read(a, start_test, end_test, f, i) for i in range(p))
        if start_test == 1:
            if f not in sq:
                return 0
            start_test = 0
        if end_test == a:
            if e in sq:
                return 0
            end_test = 0
        if start_test and end_test:
            assert start_test == end_test + 1
            col = 3*end_test
        elif start_test:
            col = 3*(start_test-1)-2
        elif end_test:
            col = 3*end_test-1
        else:
            col = 0
        # Multiplication by a nonzero square preserves B and the set S.
        norm = 0 if f == 0 else 1 if f in sq else p-1
        mult = norm*pow(f, -1, p) % p if f else 1
        assert mult in sq and 0 <= col <= 3*(a-1)
        return table[norm, mult*e % p, a, col]

    return read


def path_table(p, w, read):
    n = 2*p + 5
    kinds = terms(w)

    def mark(i):
        return i if i < 5 else (B if i < p+5 else C)

    @cache
    def compute(i, j):
        a, b = mark(i), mark(j)
        if i == j:
            return (0,)*(n+1)
        bs = i-5 if a == B else None
        be = j-5 if b == B else None
        cs = j-p-5 if b == C else None
        ce = i-p-5 if a == C else None
        v = 0
        for (h, t, u), ways in kinds[a, b].items():
            v += (ways * read(*t, bs, be) * read(*u, cs, ce)) << (BITS*h)
        return decode(v, n)
    sq = {i*i % p for i in range(1, p)}

    def evaluate(i, j):
        # Independent square multipliers on B and C preserve incidence
        # to every special vertex, as well as the forward order B -> C.
        for start in (5, 5+p):
            a, b = i-start, j-start
            z = a if 0 < a < p else b
            if 0 < z < p:
                f = (1 if z in sq else -1)*pow(z, -1, p) % p
                assert f in sq
                if 0 <= a < p:
                    i = start + a*f % p
                if 0 <= b < p:
                    j = start + b*f % p
        return compute(i, j)

    return tuple(tuple(evaluate(i, j) for j in range(n)) for i in range(n))
