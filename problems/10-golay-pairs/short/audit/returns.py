"""Check the integral congruence, the two products, and the tiling table.
Run with Python 3.10 or newer and assertions enabled.
"""
from collections import Counter, defaultdict
from functools import cache
from math import gcd, isqrt
from random import Random

if not __debug__:
    raise RuntimeError("run without -O so the checks execute")


def poly(items):
    out = Counter()
    for i, a in items:
        out[i] += a
    return {i: a for i, a in out.items() if a}


def row(values):
    return poly(enumerate(values))


def signs(string):
    assert set(string) == {"+", "-"}
    return row(1 if ch == "+" else -1 for ch in string)


def at(p, offset=0, factor=1, stride=1):
    return {stride*i+offset: factor*a for i, a in p.items() if factor*a}


def add(*ps):
    return poly(item for p in ps for item in p.items())


def sub(p, q):
    return add(p, at(q, factor=-1))


def mul(p, q):
    return poly((i+j, a*b) for i, a in p.items() for j, b in q.items())


def star(p):
    return at(p, stride=-1)


def divide(p, m):
    assert all(a % m == 0 for a in p.values())
    return {i: a//m for i, a in p.items()}


def perp(h):
    a, b = h
    return at(star(b), factor=-1), star(a)


def pair_add(*pairs):
    return tuple(add(*parts) for parts in zip(*pairs))


def pair_mul(h, p):
    return tuple(mul(a, p) for a in h)


def product(h, k):
    return pair_add(pair_mul(h, k[0]), pair_mul(perp(h), k[1]))


def det(h, k):
    return sub(mul(h[0], k[1]), mul(h[1], k[0]))


def inner(h, k):
    return add(*(mul(star(a), b) for a, b in zip(h, k)))


def norm(h):
    return inner(h, h)


def energy(h):
    return sum(a*a for part in h for a in part.values())


def ternary(h):
    return all(abs(a) == 1 for part in h for a in part.values())


def normalized(h):
    t = min(i for part in h for i in part)
    return tuple(at(p, -t) for p in h)


def mirror(h, n):
    return h[0], at(star(h[1]), n-1)


def binary(f):
    # Test the original, ordinary positive-lag equations first.
    n = len(f[0])
    assert n > 0 and ternary(f)
    assert all(set(p) == set(range(n)) for p in f)
    for lag in range(1, n):
        assert sum(p[i]*p[i+lag] for p in f for i in range(n-lag)) == 0
    if n > 1:
        x, y = f
        assert all(x[i]*y[i] == -x[n-1-i]*y[n-1-i] for i in range(n))
    return n


def halves(f):
    n = len(f[0])
    j = {n-1: 1}
    u = tuple(divide(p, 2) for p in pair_add(f, pair_mul(perp(f), j)))
    assert norm(u) == {0: n} and ternary(u) and u[0].keys() == u[1].keys()
    assert pair_add(u, pair_mul(perp(u), {n-1: -1})) == f
    g = divide(add(*u), 2), divide(sub(*u), 2)
    assert norm(g) == {0: n//2} and ternary(g) and not (g[0].keys() & g[1].keys())
    return u, g


def projected(f, h, d):
    n = len(f[0])
    assert n % d == 0 and d > 1 and d % 2 == 1
    k = divide(inner(f, h), d), divide(det(f, h), d)
    assert pair_mul(product(f, k), {0: d}) == pair_mul(h, {0: 2*n})
    nh = norm(h)
    divide(nh, d)
    assert at(norm(k), factor=d*d) == at(nh, factor=2*n)
    w = energy(h)
    if w % 2:
        assert w >= d*d
        for p in k:
            residues = Counter()
            for i, a in p.items():
                residues[i % n] += a
            assert all(residues[i] % 2 for i in range(n))
            if w == d*d:
                assert len(p) == n and all(abs(a) == 1 for a in p.values())
    if max(nh, default=0) > 0:
        lag = max(nh)
        epsilon = 1 if nh[lag] > 0 else -1
        folded = tuple(poly((i % lag, a*(-epsilon)**((i//lag) % 2))
                            for i, a in p.items()) for p in h)
        assert energy(folded) == w - 2*abs(nh[lag])
    return k


def short(f, h):
    n = len(f[0])
    p, q = projected(f, h, 5)
    assert norm(h) == {0: 10} and ternary(h) and h[0].keys() == h[1].keys()
    for i in range(min(h[0])-n, max(h[0])+2):
        contributions = [a*t[j-i] for u, t in zip(h, f) for j, a in u.items()
                         if i <= j < i+n]
        if len(contributions) % 2:
            assert len(contributions) == 5
        if p.get(i):
            assert all(a*p[i] > 0 for a in contributions)
    for j, u in enumerate(h):
        for i, a in u.items():
            delta = [{}, {}]
            delta[j] = {i: -5*a}
            projected(f, pair_add(h, delta), 5)
    k = divide(inner(h, f), 10), divide(det(h, f), 10)
    assert product(h, k) == f and det(f, h) == at(k[1], factor=-10)
    assert ternary(k) and norm(k) == {0: n//5}
    # Exchange, including when n/10 is even, as a polynomial identity.
    assert product(mirror(k, n), mirror(h, n)) == mirror(f, n)
    assert norm(mirror(k, n)) == {0: n//5}
    u, g = halves(f)
    c, d = divide(inner(h, u), 10), divide(det(h, u), 10)
    assert product(h, (c, d)) == u
    g1, g2 = (divide(add(*h), 2), divide(sub(*h), 2)), (c, at(d, factor=-1))
    assert ternary(g1) and ternary(g2) and not (g1[0].keys() & g1[1].keys())
    assert norm(g1) == {0: 5} and product(g1, g2) == g
    # Reconstruct from the disjoint factorization in both orientations.
    for a, b in (g1, perp(g1)):
        left = (a, b)
        right = (divide(inner(left, g), 5), divide(det(left, g), 5))
        assert product(left, right) == g
        hh = add(a, b), sub(a, b)
        uu = product(hh, (right[0], at(right[1], factor=-1)))
        assert uu == u and norm(hh) == {0: 10}
        recovered = pair_add(uu, pair_mul(perp(uu), {n-1: -1}))
        assert recovered == f
        divide(det(recovered, hh), 10)
    # Verify the actual packing, including where packed lags have several preimages.
    spacing = gcd(*(i - min(h[0]) for i in h[0]))
    assert n % (10*spacing) == 0
    length = n//(10*spacing)
    expected = {i+10*spacing*j for i in range(spacing) for j in range(length)}
    packed = []
    for p in k:
        moved = at(p, -min(p))
        assert set(moved) == expected
        packed.append({i % spacing + spacing*(i//(10*spacing)): a for i, a in moved.items()})
    assert binary(packed) == n//10
    return spacing


def all_pairs(n):
    """Every ordered pair with first signs positive, directly by mismatch counts."""
    masks = [(k, (1 << (n-k))-1, n-k) for k in range(1, n)]
    candidates = defaultdict(list)
    # At z=1 the sums of the two rows have squared sum 2n.
    # For n=10,20 these squares are distinct. Store the less frequent side.
    assert isqrt(n)**2 != n
    for bits in range(0, 1 << n, 2):
        sq = (n-2*bits.bit_count())**2
        if n < sq <= 2*n and isqrt(2*n-sq)**2 == 2*n-sq:
            key = bytes(((bits ^ (bits >> k)) & m).bit_count() for k, m, _ in masks)
            candidates[key].append(bits)
    for bits in range(0, 1 << n, 2):
        sq = (n-2*bits.bit_count())**2
        if sq < n and isqrt(2*n-sq)**2 == 2*n-sq:
            opposite = bytes(u-((bits ^ (bits >> k)) & m).bit_count() for k, m, u in masks)
            for other in candidates.get(opposite, ()):
                pair = tuple(row(1-2*((s >> i) & 1) for i in range(n)) for s in (bits, other))
                assert binary(pair) == n
                yield pair
                yield pair[::-1]


def first_returns(f, d=5, limit=10):
    """All first returns of the determinant residue to zero. No width cutoff."""
    x, y = f
    n = len(x)
    allowed = defaultdict(list)
    for a in range(-isqrt(limit), isqrt(limit)+1):
        bound = isqrt(limit-a*a)
        for b in range(-bound, bound+1):
            terms = tuple((x[i]*b-y[i]*a) % d for i in range(n))
            allowed[-terms[0] % d].append((a*a+b*b, (a, b), terms[1:]))
    ans = []

    def extend(state, budget, path):
        for cost, ab, delta in allowed[state[0]]:
            if cost > budget or (not path and not cost):
                continue
            pending = tuple((s+t) % d for s, t in zip(state[1:]+(0,), delta))
            if not any(pending):
                h = tuple(row(p) for p in zip(*(path + [ab])))
                divide(det(f, h), d)
                ans.append(h)
            elif cost < budget:
                extend(pending, budget-cost, path + [ab])

    extend((0,)*(n-1), limit, [])
    # A second nonzero excursion can never fit in this budget for the tested inputs.
    assert all(energy(h) == limit for h in ans)
    return ans



def right4(f):
    """Direct finite search for H∘K=F with norm(K)=4, independent of congruence."""
    x, y = f
    n = len(x)
    # Both factors have l1 equal to energy since l1(F)=2n=(n/2)*4.
    # K has two signs in each row at opposite relative signs and equal spacing.
    # Translate H to have union of supports [min,max]=[0,w]. Its first and
    # reflected copies then start at c,e, the two extrema 0 and n-1-w-t.
    lefts = []
    for w in range(1, n-1):
        for t in range(1, n-w):
            end = n-1-w-t
            for c, e in {(0, end), (end, 0)}:
                for eta in (1, -1):
                    for tau in (1, -1):
                        a, b = {}, {}
                        for i in range(w+1):
                            # 4H = F C^* - F^perp D.
                            u = x[i+c] + eta*x[i+c+t] + tau*(y[e+w-i] - eta*y[e+w+t-i])
                            v = y[i+c] + eta*y[i+c+t] - tau*(x[e+w-i] - eta*x[e+w+t-i])
                            if u % 4 or v % 4 or (i in (0, w) and not (u or v)):
                                break
                            if u:
                                a[i] = u//4
                            if v:
                                b[i] = v//4
                        else:
                            h = a, b
                            k = {c: 1, c+t: eta}, {e+w: tau, e+w+t: -eta*tau}
                            if energy(h) == n//2 and product(h, k) == f:
                                assert norm(h) == {0: n//2} and norm(k) == {0: 4}
                                lefts.append(h)
    return lefts


def split20(g):
    """Direct integral norm 5 factor test for G, independent of H or F."""
    # The right factor has norm 2, so absorbs into (1,sign*z^k) up to a
    # signed shift of the left factor. The left factor is then read by inversion.
    if len(g[0]) != len(g[1]):
        return []
    k = min(g[0]) + max(g[1])
    if {k-j for j in g[1]} != set(g[0]):
        return []
    lefts = []
    for sign in (1, -1):
        left = tuple(divide(u, 2) for u in pair_add(g, pair_mul(perp(g), {k: -sign})))
        assert product(left, ({0: 1}, {k: sign})) == g and norm(left) == {0: 5}
        assert ternary(left) and not (left[0].keys() & left[1].keys())
        lefts.append(left)
    return lefts


def determinant_tests():
    for n in (10, 20):
        counts, spacings = Counter(), Counter()
        for f in all_pairs(n):
            _, g = halves(f)
            solutions = first_returns(f)
            if n == 20:
                factors, splits = right4(f), split20(g)
                assert bool(factors) == bool(solutions) == bool(splits)
                assert all(h in solutions for h in factors)
                for a, b in splits:
                    assert normalized((add(a, b), sub(a, b))) in solutions
            counts[len(solutions)] += 1
            if not solutions:
                continue
            assert len(solutions) == 4
            h = solutions[0]
            expected = [normalized(pair_mul(k, {0: sign}))
                        for k in (h, perp(h)) for sign in (-1, 1)]
            assert all(k in solutions for k in expected)
            values = {short(f, k) for k in solutions}
            assert len(values) == 1
            spacings[values.pop()] += 1
        print(f"length {n}: {sum(counts.values())} normalized pairs; "
              f"solution counts {dict(counts)}; spacing counts {dict(spacings)}", flush=True)


def covering_tests(max_n=100):
    table = {(1, 3): (2, 0), (2, 3): (1, 0), (3, 1): (0, 4), (4, 1): (0, 3)}
    tried, successes, coincident, dilated = 0, 0, 0, 0
    for n in range(5, max_n+1, 5):
        full = (1 << n)-1
        for s in range(1, (n+1)//2):
            for r in range(1, n-2*s):
                if r in (s, 2*s):
                    continue
                tried += 1
                t = (0, s, 2*s, r, r+2*s)
                masks = (sum(1 << i for i in t), sum(1 << (r+2*s-i) for i in t))

                incidence = [[] for _ in range(n)]
                for start in range(n-r-2*s):
                    for mask in masks:
                        tile = mask << start
                        sites = tile
                        while sites:
                            bit = sites & -sites
                            incidence[bit.bit_length()-1].append(tile)
                            sites ^= bit

                @cache
                def cover(remaining):
                    if not remaining:
                        return 1
                    positions = remaining
                    best = None
                    while positions:
                        bit = positions & -positions
                        positions ^= bit
                        options = [v for v in incidence[bit.bit_length()-1] if (v & remaining) == v]
                        if not options:
                            return 0
                        if best is None or len(options) < len(best):
                            best = options
                        if len(best) == 1:
                            break
                    return sum(cover(remaining ^ tile) for tile in best)

                count = cover(full)
                cover.cache_clear()
                h = gcd(r, s)
                rs = r//h, s//h
                predicted = rs in table and n % (10*h) == 0
                assert count == int(predicted), (n, r, s, count, predicted)
                coincident += (2*r % s == 0)
                if predicted:
                    successes += 1
                    dilated += (h > 1)
                    union = 0
                    for mask, start in zip(masks, table[rs]):
                        for block in range(0, n, 10*h):
                            for residue in range(h):
                                tile = mask << (block + residue + h*start)
                                assert not (union & tile)
                                union |= tile
                    assert union == full
    print(f"tilings through {max_n}: {tried} triples, {coincident} with coincident "
          f"side progressions, {successes} tilings, {dilated} dilated", flush=True)



def composite_exclusion(f):
    """Independent bound for this length 100 example. No ternary assumption."""
    # Put p=P, q=z^(-99)Q. At d=25 the inverse relation reads
    # 8H=Fp+JF^perp q. Hence p=q modulo two. Set c=(p+q)/2, e=(p-q)/2.
    # Then 4H=Uc+Ve for V=F-U. Energy(H)<=50 implies energy(c,e)<=8.
    u, _ = halves(f)
    v = tuple(sub(x, y) for x, y in zip(f, u))
    assert ternary(v) and v[0].keys() == v[1].keys()
    a, b = (sum(1 << i for i in part[0]) for part in (u, v))
    assert (a ^ b) == (1 << 100)-1 and not (a & b)
    if b & 1:
        a, b = b, a
    # Check a c + b e = 0 mod 2 for weight <=8 by all possible first returns.
    # If c,e both even, halve once and repeat. A second halving would force
    # the original energy to be at least 16 unless both polynomials are zero.
    assert a & 1 and b and not b & 1
    pending = [(b >> 1, 7)]  # First nonzero input necessarily (0,1).
    visits = 0
    while pending:
        state, budget = pending.pop()
        visits += 1
        assert state
        forced = state & 1
        for free in (0, 1):
            cost = forced + free
            if cost > budget:
                continue
            rest = state ^ (a if forced else 0) ^ (b if free else 0)
            assert rest & 1 == 0 and rest != 0
            if cost < budget:
                pending.append((rest >> 1, budget-cost))
    assert not right4(f)
    print(f"length 100: {visits} states, no positive energy at most 50 modulo 25, "
          "no factor with right norm 4", flush=True)


def examples():
    f = signs("+++++-+--+"), signs("++--+++-+-")
    assert binary(f) == 10
    x, y = f
    bad = add(x, at(y, 10)), sub(x, at(y, 10))
    assert binary(bad) == 20 and not first_returns(bad)
    projected(bad, ({-19: 5}, {}), 5)
    print("length 20 concatenation: energy 25 present, no positive energy at most 10 modulo 5", flush=True)
    h, _ = halves(f)
    # h=2, l=2. Packing maps distinct old lags 1 and 19 to the same new lag 1.
    hh = tuple(at(p, stride=2) for p in h)
    kk = ({0: 1, 1: 1, 20: 1, 21: -1}, {18: -1, 19: -1, 38: 1, 39: -1})
    big = product(hh, kk)
    assert binary(big) == 40 and short(big, hh) == 2
    print("length 40 test: h=2, l=2, packed length 4", flush=True)
    f100 = product(h, (at(x, stride=10), at(y, 9, -1, 10)))
    assert binary(f100) == 100
    assert short(f100, h) == 1
    composite_exclusion(f100)
    # A genuine nonunit lift at d=25. The unscaled h fails the congruence.
    assert any(a % 25 for a in det(f100, h).values())
    lifted = pair_mul(h, {0: 5})
    assert energy(lifted) == 250
    rng = Random(231217)
    def random_row():
        return poly((rng.randint(-170, 180), rng.randint(-11, 11)) for _ in range(3))
    tests = [lifted, ({-101: 25}, {}), ({}, {212: -25})]
    for eps in (1, -1):
        tests.append(pair_mul(lifted, {-167: eps, -141: 1}))
    for _ in range(16):
        j = pair_add(product(f100, (random_row(), random_row())),
                     pair_mul(lifted, random_row()),
                     pair_mul((random_row(), random_row()), {0: 25}))
        tests.append(j)
    for j, k in zip(tests, tests[1:] + tests[:1]):
        projected(f100, j, 25)
        divide(inner(j, k), 25)
        divide(det(j, k), 25)
    print(f"length 100 test: {len(tests)} Laurent columns modulo 25, "
          f"{sum(energy(j)%2 for j in tests)} of odd energy", flush=True)


if __name__ == "__main__":
    examples()
    determinant_tests()
    covering_tests()
    print("All checks passed.")
