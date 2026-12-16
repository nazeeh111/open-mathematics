"""Independent checks of the length-170 short-column computation.

From the problem directory run python3 -B energy170/verify170.py    (Python 3.10+, no -O)
Read only ternary/pairs.tsv and energy170/records/ below that directory.
No project code is imported. The long searches and the arbitrary-span bound
for unaligned ternary pairs are external. The checks here reconstruct inputs,
case transfers, channel witnesses, and all terminal decisions.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]
RECORDS = ROOT / "energy170" / "records"
N = 170
M = N // 2


def lag_signature(x):
    """Ordinary autocorrelations including energy at index zero."""
    r = [0] * len(x)
    occupied = [(i, v) for i, v in enumerate(x) if v]
    for i, u in occupied:
        r[0] += u*u
        for j, v in occupied:
            if i < j:
                r[j-i] += u*v
    return tuple(r)


def ternary(span, weight, end):
    for indices in combinations(range(1, span), weight-2):
        for signs in product((-1, 1), repeat=weight-2):
            row = [1] + [0]*(span-1) + [end]
            for j, c in zip(indices, signs):
                row[j] = c
            yield tuple(row)


def orientations(x, y):
    for a, b in ((x, y), (y, x)):
        for u, v in product((a, a[::-1]), (b, b[::-1])):
            for sign in (1, -1):
                yield tuple(tuple(c*w[0]*sign**i for i, c in enumerate(w)) for w in (u, v))


def canonical(x, y):
    return min(orientations(x, y))


def ratio(x, y, p, q):
    """Compare normalized ratios by ordinary cross products over F5."""
    delta = [0] * (len(x) + len(p) - 1)
    for i, (u, v) in enumerate(zip(x, y)):
        for j, (a, b) in enumerate(zip(p, q)):
            delta[i+j] += y[0]*u*b - x[0]*v*a
    return all(c % 5 == 0 for c in delta)


def check_aligned(x, y):
    # Equal normalized supports. Compute the two starts and spans directly.
    lengths = [[i for i, (a, b) in enumerate(zip(x, y)) if a + sign*b]
               for sign in (1, -1)]
    a = lengths[1][0]
    g, remainder = divmod(len(x)-1-a, 2)
    assert not remainder and g > 0 and a > 0 and a not in (g, 2*g)
    found = 0
    for theta, eps in product((-2, 2), (-1, 1)):
        p, q = [0]*(a+g+1), [0]*(a+g+1)
        p[0] = q[0] = 1
        p[g] = q[g] = theta
        p[a], q[a] = eps, -eps
        p[-1], q[-1] = -eps*theta, eps*theta
        found += ratio(x, y, p, q)
    assert found == 1


def unaligned_classes():
    # Evaluation at 1 gives odd row sums. Each row has at least two sites.
    # Normalize both first signs and put the positive last sign on the left.
    classes = set()
    for span in range(1, 14):
        for w in (3, 5, 7):
            if max(w, 10-w) > span+1:
                continue
            right = defaultdict(list)
            for y in ternary(span, 10-w, -1):
                right[lag_signature(y)[1:]].append(y)
            for x in ternary(span, w, 1):
                for y in right.get(tuple(-v for v in lag_signature(x)[1:]), ()):
                    sx, sy = tuple(map(abs, x)), tuple(map(abs, y))
                    if sx == sy:
                        check_aligned(x, y)
                    elif sx == sy[::-1]:
                        halves = [tuple((u-v)//2 for u, v in zip(x, y[::-1])),
                                  tuple((u+v)//2 for u, v in zip(y, x[::-1]))]
                        assert tuple(map(sum, zip(*map(lag_signature, halves)))) == (5,)+(0,)*span
                    else:
                        h = gcd(*(i for i in range(span+1) if x[i] or y[i]))
                        classes.add(canonical(x[::h], y[::h]))
    tab = set()
    decode = {"0": 0, "+": 1, "-": -1}
    for row in (ROOT / "ternary" / "pairs.tsv").read_text().splitlines()[1:]:
        weight, width, a, b, _ = row.split()
        if weight == '10':
            assert len(a) == len(b) == int(width)
            tab.add(canonical(*(tuple(decode[c] for c in w) for w in (a, b))))
    assert tab == classes and len(tab) == 8
    return {pair for c in classes for pair in orientations(*c)}


def exceptions():
    # Directly enumerate all integer rows through span four, including ±3.
    pairs = set()
    for span in range(1, 5):
        rows = defaultdict(list)
        for x in product(range(-3, 4), repeat=span+1):
            if x[0] > 0 and x[-1] and sum(t*t for t in x) <= 8:
                rows[lag_signature(x)].append(x)
        for (energy, *lags), left in rows.items():
            for x, y in product(left, rows.get((10-energy, *(-t for t in lags)), ())):
                if x[0] != y[0] or max(map(abs, x+y)) <= 1:
                    continue
                if gcd(*(i for i in range(span+1) if x[i] or y[i])) == 1:
                    pairs.add((x, y))
    assert len(pairs) == 36
    assert ((1, 2, -1, 1), (1, 0, -1, -1)) in pairs
    assert sum(max(map(abs, x)) == 2 and max(map(abs, y)) == 1 for x, y in pairs) == 16
    return pairs


def check_filters():
    filters = {}
    for line in (RECORDS / "filters.tsv").read_text().splitlines():
        key, a, b = line.split()
        p, q = tuple(map(int, a)), tuple(map(int, b))
        r = len(p)-1
        assert len(q) == r+1 and 1 <= r <= 8 and p[0] == q[0] == 1
        assert max(p+q) < 5 and all(p[i]*q[-1] % 5 == q[r-i] for i in range(r+1))
        # The 2r shifts span all polynomials of degree < 2r iff p,q are coprime.
        rows = [[0]*i + list(f) + [0]*(r-i-1) for f in (p, q) for i in range(r)]
        for i in range(2*r):
            u = next(row for row in rows if row[i] % 5)
            rows.remove(u)
            rows = [[(v*u[i]-t*row[i]) % 5 for v, t in zip(row, u)] for row in rows]
        assert key not in filters
        filters[key] = p, q
    for prefix, inputs, count in [('P', unaligned_classes(), 28), ('E', exceptions(), 10)]:
        names = set()
        for x, y in inputs:
            options = [(x, y)]
            if prefix == 'P':
                options.append(tuple(tuple(c*(-1)**i for i, c in enumerate(w)) for w in (x, y)))
            matches = {k for k, (p, q) in filters.items() if k.startswith(prefix)
                       and any(ratio(u, v, p, q) for u, v in options)}
            assert len(matches) == 1
            names.update(matches)
        assert len(names) == count
    assert len(filters) == 38
    print("Ordinary coefficients reproduce 8 ternary classes, 28 primitive filters and 10 exceptional filters.")
    return filters


def initial_prefix(s, a, eps):
    """First impossible site, using reachable signed A values before i=a+g."""
    reachable = []
    for i in range(M-1-s):
        previous = reachable[i-a] if i >= a else {0}
        choices = (-1, 1) if (i//s) % 2 == 0 else (0,)
        now = set()
        for c, u in product(choices, previous):
            d = (c-2*eps*u) % 5
            if d in (0, 1, 4):
                assert bool(c) == bool(d)
                now.add((c-eps*u) % 5)
        if not now:
            return i
        reachable.append(now)
    return len(reachable)


def triples():
    kept = []
    total = 0
    for s in range(1, M):
        for a in range(1, M-1-s):
            stop = initial_prefix(s, a, 1)
            assert stop == initial_prefix(s, a, -1)
            for g in range(1, M-s-a):
                if a in (g, 2*g):
                    continue
                total += 1
                if a+g <= stop:
                    kept.append((s, a, g))
    assert (total, len(kept)) == (92428, 33347)
    print("Signed initial coefficients retain", len(kept), "of", total, "triples.")
    return kept


def blocks(s):
    return ''.join('10'[(j//s) % 2] for j in range(M))


def complete(half):
    return half + ''.join('1' if c == '0' else '0' for c in half[::-1])


def channel_witness(word, s, h, p, q):
    """Recover possible W inputs on each residue without distance pruning."""
    assert complete(word[:M]) == word and word.index('0') == s and h > 0
    zero = (0,)*(len(p)-1)
    for offset in range(h):
        states = {zero}
        for i in range(offset, N-s, h):
            successors = set()
            for state, w in product(states, range(5)):
                values = (w,) + state
                c, d = [sum(u*v for u, v in zip(values, f)) % 5 for f in (p, q)]
                if c in (0, 1, 4) and d in (0, 1, 4):
                    if bool(c) == (word[i] == '1') and bool(d) == (word[s+i] == '0'):
                        successors.add(values[:-1])
            states = successors
        assert zero in states


def channel(filters):
    words = set()
    rows = iter((RECORDS / 'channel.txt').read_text().splitlines())
    totals = Counter()
    for label, (p, q) in filters.items():
        hits = 0
        while True:
            tag, key, *tail = next(rows).split()
            assert key == label
            if tag == 'done':
                count, found = map(int, tail)
                assert hits == found and count > 0
                totals[label[0]] += count
                totals['hits'] += hits
                break
            assert tag == 'hit'
            h, s, word = tail
            channel_witness(word, int(s), int(h), p, q)
            hits += 1
            words.add(word[:M])
    assert next(rows, None) is None
    assert totals == {'P': 287320662, 'E': 305252062, 'hits': 12} and len(words) == 6
    print("All 12 reported channel hits admit signed field witnesses on 6 masks.")
    return words


def stage(name, cases, cap, words):
    rows = iter((RECORDS / (name+'.txt')).read_text().splitlines())
    todo, hits, peak = [], 0, 0
    signed = name == 'ordered'
    for key in cases:
        incomplete = False
        for params in (product((2, -2), (1, -1)) if signed else [()]):
            count = 0
            while True:
                tag, s, a, g, *tail = next(rows).split()
                assert tuple(map(int, (s, a, g))) == key
                if tag != 'hit':
                    break
                word, = tail
                assert len(word) == M and set(word) <= set('01')
                assert word[:sum(key)] == blocks(key[0])[:sum(key)]
                words.add(word)
                count += 1
            assert tuple(map(int, tail[:-1])) == params
            nodes = int(tail[-1])
            assert nodes > 0 and tag == ('done' if nodes <= cap else 'defer')
            assert (tag == 'done' or count == 0) and count <= 1000
            peak = max(peak, nodes)
            incomplete |= tag == 'defer'
            hits += count
        if incomplete:
            todo.append(key)
    assert next(rows, None) is None
    print(name, len(cases), "triples,", hits, "hits,", len(todo), "deferred, peak", peak)
    return todo, hits, peak


def eliminate(equations, dim):
    """F2. Lowest pivot first. Constant term at bit dim."""
    pivots = {}
    for r in equations:
        while r:
            j = (r & -r).bit_length()-1
            if j == dim:
                return None
            if j not in pivots:
                pivots[j] = r
                break
            r ^= pivots[j]
    return pivots


def forms(pivots, dim):
    """Output affine expressions for all variables, constant after free bits."""
    free = dim-len(pivots)
    values = [0]*dim + [1 << free]
    index = 0
    for j in reversed(range(dim)):
        if j not in pivots:
            values[j] = 1 << index
            index += 1
        else:
            for k in range(j+1, dim+1):
                if (pivots[j] >> k) & 1:
                    values[j] ^= values[k]
    return values[:-1], free


def sign_test(s, t):
    # X_i=Y_i on S. T determines X and Y at each opposite mirror site.
    owner, x, y = [None]*N, [0]*N, [0]*N
    for b, i in enumerate(j for j in range(N) if s >> j & 1):
        j = N-1-i
        owner[i] = owner[j] = b
        x[i] = y[i] = 1
        x[j] = 1-2*(t >> i & 1)
        y[j] = -x[j]
    # Collect the ordinary, integer binary autocorrelation polynomials.
    lags = []
    low = []
    for k in range(1, N):
        coeff = Counter()
        for i in range(N-k):
            j = i+k
            coeff[tuple(sorted((owner[i], owner[j])))] += x[i]*x[j] + y[i]*y[j]
        assert set(coeff.values()) <= {0, 4}
        edges = [uv for uv, c in coeff.items() if c]
        assert len(edges) % 2 == 0
        row = ((len(edges)//2) % 2) << M
        for a, b in edges:
            row ^= (1 << a) ^ (1 << b)
        low.append(row)
        lags.append(edges)
    basis = eliminate(low, M)
    if basis is None:
        return 'parity', 0
    affine, d = forms(basis, M)
    q = d*(d-1)//2
    high = []
    for edges in lags:
        # Expand XOR(v_i) modulo 4 as sum(v_i)-2*sum_{i<j}v_i*v_j.
        # The low bit vanishes identically. Divide by two and reduce modulo two.
        constant = -len(edges)//2
        linear = [0]*d
        row = 0
        for a, b in edges:
            mask = affine[a] ^ affine[b]
            c = mask >> d
            constant += c
            indices = [i for i in range(d) if mask >> i & 1]
            for i in indices:
                linear[i] += 1-2*c
            for i, j in combinations(indices, 2):
                row ^= 1 << (j*(j-1)//2 + i)
        for i, coeff in enumerate(linear + [constant]):
            assert coeff % 2 == 0
            row |= ((coeff//2) % 2) << (q+i)
        high.append(row)
    basis = eliminate(high, q+d)
    if basis is None:
        return 'mod8', 0
    projection = {i-q: r >> q for i, r in basis.items() if i >= q}
    sub, r = forms(projection, d)
    assert r <= 16, "Large dimension would be unresolved"
    for trial in range(1 << r):
        point = (1 << d) | sum((((trial | (1 << r)) & c).bit_count() % 2) << j
                               for j, c in enumerate(sub))
        signs = [1-2*((c & point).bit_count() % 2) for c in affine]
        xx, yy = [[v*signs[b] for b, v in zip(owner, row)] for row in (x, y)]
        signature = tuple(map(sum, zip(lag_signature(xx), lag_signature(yy))))
        assert signature[0] == 2*N and any(signature[1:]), "Complementary signing found"
    return 'exact', r


def terminal(word):
    s = int(complete(word)[::-1], 2)
    # Each row represents one coefficient of S*T with unknown bits T.
    conv = [0]*(2*N)
    for i in range(N):
        if (s >> i) & 1:
            for j in range(N):
                conv[i+j] |= 1 << j
    # Modulo J, folding once by z^N+1=(z+1)J leaves a multiple
    # of J exactly if all N coefficients coincide. Impose T_0=1.
    folded = [conv[i] ^ conv[i+N] for i in range(N)]
    rows = [r ^ folded[-1] ^ (1 << N) for r in folded[:-1]] + [1 | (1 << N)]
    basis = eliminate(rows, N)
    if basis is None:
        return f'{s:x}', '-', 'nonunit', 0
    assert len(basis) == N
    t = sum(c << i for i, c in enumerate(forms(basis, N)[0]))
    # Check every coefficient in the ordinary product identity.
    both = s & t
    for i, r in enumerate(conv):
        support = ((1 << N)-1) << max(0, i-N+1)
        support &= (1 << (i+1))-1
        if (((r & t).bit_count() + (support & both).bit_count()) % 2) != (i == N-1):
            return f'{s:x}', f'{t:x}', 'identity', 0
    assert all((t >> i ^ t >> (N-1-i)) & 1 for i in range(M))
    return f'{s:x}', f'{t:x}', *sign_test(s, t)


def main():
    words = channel(check_filters()) | {blocks(s) for s in range(1, M+1)}
    more, hits, _ = stage('initial', triples(), 1000, words)
    assert (len(more), hits) == (976, 112)
    last, hits, _ = stage('ordered', more, 250000, words)
    assert (len(last), hits) == (194, 0)
    rest, hits, peak = stage('last', last, 100000, words)
    assert (rest, hits, peak) == ([], 2, 32885)
    results = [terminal(w) for w in sorted(words)]
    archive = [tuple(line.split()) for line in (RECORDS / 'selectors.tsv').read_text().splitlines()]
    assert len(results) == 155 and [tuple(map(str, row)) for row in results] == archive
    print("Terminal classifications:", dict(Counter(row[2] for row in results)))
    final = {w.index('0'): result[2:] for w, result in zip(sorted(words), results)
             if result[2] not in ('nonunit', 'identity')}
    assert all(w == blocks(w.index('0')) for w, result in zip(sorted(words), results)
               if result[2] not in ('nonunit', 'identity'))
    assert final == {2: ('mod8', 0), 64: ('parity', 0), 78: ('mod8', 0),
                     82: ('parity', 0), 84: ('exact', 3)}
    print("Final starting blocks and sign exclusions:", final)


if __name__ == '__main__':
    main()
