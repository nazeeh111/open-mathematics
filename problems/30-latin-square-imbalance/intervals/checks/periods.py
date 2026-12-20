"""Check the digit, slope and insertion formulas, then build two permutations."""
from collections import Counter
from random import Random

from twelve import SEED, bit_distance, distance

OTHER = (0, 5, 9, 7, 6, 11, 2, 10, 1, 4, 8, 3)


def digits():
    # A small example with J={0,1,2,3,6}. Only the two residues ±4
    # need to meet the averaged target for this local check.
    pi = [(0, 1, 2, 3, 5, 6, 4, 7, 8), (0, 2, 4, 6, 7, 1, 3, 5, 8)]
    m, t = 3, 9
    for copies in (1, 3):
        orders = pi*copies
        L = len(orders)
        M = 2*L**m
        W = M//L
        B = M*t
        A = set(range(m)) | set(range(0, t, m))
        y = W*len(A)
        bands = []
        seen = Counter()
        rho = [None]*B
        for x in range(B//2):
            ell, i = divmod(x, t)
            a = ell//L**(i % m) % L
            bands.append(a)
            slot = a*t+orders[a][i]
            rho[x] = slot*W+seen[slot]
            rho[x+B//2] = (slot+1)*W-1-seen[slot]
            seen[slot] += 1
        assert sorted(rho) == list(range(B)) and rho[0] == 0
        fast = bit_distance(rho)
        S = [i for i, v in enumerate(rho) if v < y]
        good = 0
        for s in range(B):
            h = s % t
            if h % m == 0:
                continue
            aggregate = sum(distance(p, h) for p in orders)
            expect = t*t*L*(L*L-1)//3+aggregate
            assert fast(s)*L**3 == M*M*expect
            overlap = sum(rho[(v+s) % B] < y for v in S)
            assert L**2*overlap == M*sum((i+h) % t in A for i in A)
            if h in (4, 5):
                assert aggregate == L*t*t//3 and fast(s)*3 == B*B
                assert rho[s] >= y and rho[-s] >= y and overlap > 0
                good += 1
        assert good == 2*M
        print(f"digit template B={B}, {good} good directed shifts, all carry cases checked")


def bulk(p, K):
    return [2*K*v + (2*K-1-(1+(i != 0))*k if turn else (1+(i != 0))*k)
            for k in range(K) for turn in (0, 1) for i, v in enumerate(p)]


def insert(F, ranks, heights):
    n = len(F)+len(heights)
    assert sorted(F) == list(range(len(F)))
    assert sorted(ranks) == list(range(len(heights)))
    order = sorted(range(len(heights)), key=ranks.__getitem__)
    assert [heights[k] for k in order] == sorted(heights)
    counts = Counter(heights)
    p = [x+sum(m for a, m in counts.items() if a <= x) for x in F]
    p += [a+k for a, k in zip(heights, ranks)]
    assert sorted(p) == list(range(n))
    return p


def half(p, s):
    d = distance(p, s)
    assert d % 2 == 0
    return d//2


def segment(F, s):
    return sum(abs(a-b) for a, b in zip(F, F[s:]))


def inside(F, e, s, a):
    n = len(F)+e
    return sum(x < a and F[j] < a for i, x in enumerate(F)
               if (j := (i+s) % n) < len(F))


def incidence(F, e, s, a):
    return sum((F[len(F)+j-s] < a)+(F[s+j-e] < a) for j in range(e))


def slope(B, h, e):
    b = 2*B
    other = (e-h) % b

    def w(x):
        return (-1)**((x % b)//B)*(1+(x % B != 0))
    d = sum(w(i-other)-w(i-h) for i in range(e))
    assert d % 2 == 0
    return d//2


def admissible(p, y):
    B = len(p)
    A = {i for i, v in enumerate(p) if v < y}
    g = {}
    for s in range(1, B):
        if s not in A and B-s not in A and 3*distance(p, s) == B*B:
            c = sum((x+s) % B in A for x in A)
            if c:
                g[s] = c
    return g


def identities(p, y, K, rng):
    B = len(p)
    b, Y = 2*B, 2*K*y
    F = bulk(p, K)
    g = admissible(p, y)
    N = len(F)
    q = K//3
    for h in range(b):
        if h % B == 0:
            continue
        s = q*b+h
        t = segment(F, s)
        d = segment(F, s+b)-t
        assert d == -4*K*distance(p, h % B)-1 and segment(F, s+2*b) == t+2*d
    ct = 0
    for e in range(3*b, 5*b):
        old = insert(F, list(range(e)), [0]*e)
        J = [Y if not i % b and rng.randrange(2) else rng.choice((0, K)) for i in range(e)]
        order = list(range(e))
        rng.shuffle(order)
        order.sort(key=J.__getitem__)
        rank = [order.index(i) for i in range(e)]
        new = insert(F, rank, J)
        for h in range(b):
            c = (e-h) % b
            if h % B not in g or c % B not in g or h == c:
                continue
            s = b*q+h
            a = half(old, s)
            zK, zY = incidence(F, e, s, K), incidence(F, e, s, Y)
            assert zK == incidence(F, e, s+b, K) and zY == incidence(F, e, s+b, Y)
            diff = slope(B, h, e)
            assert half(old, s+b)-a == diff
            count = inside(F, e, s, Y)
            assert inside(F, e, s, K) == 0
            dc = inside(F, e, s+b, Y)-count
            assert dc == 2*(g[c % B]-g[h % B])
            inc = -J.count(Y)*(count+zY)-J.count(K)*zK
            diff -= J.count(Y)*dc
            for i, d in enumerate(J):
                if d == K and i % b in (h, c):
                    x = N+i-s if i % b == h else s+i-e
                    assert F[x] == x//b
                    inc += K+rank[i]-F[x]-J.count(0)
                    diff += 1 if i % b == h else -1
            assert half(new, s)-a == inc
            assert half(new, s+b)-half(new, s) == diff
            ct += 1
    return ct
def actual(p, K, e, h, high, first, second, neutral, amount):
    # Small examples selected by the exact insertion formula. They exercise
    # one reflected pair of residues per order, outside the asymptotic regime.
    B = len(p)
    b = 2*B
    n = b*K+e
    y = 4
    g = admissible(p, y)
    c = (e-h) % b
    assert n % 3 == 1 and h != c
    assert first-second == 2*high*(g[c % B]-g[h % B])-slope(B, h, e)
    F = bulk(p, K)
    active = list(range(h, e, b))[:first]+list(range(c, e, b))[:second]
    spare = list(range(0, e, b))
    top = spare[:high]
    spare = spare[high:high+neutral]
    assert len(spare) == neutral and len(active) == first+second
    count = len(active)
    low = e-count-neutral-high
    z = list(range(count+neutral))
    for bit in (0, 1):
        u, v = divmod(amount+bit, count)
        order = [i+u+(i >= count-v) for i in range(count)]
        other = [i for i in z if i not in order]
        assert len(other) == neutral and sum(order)-count*(count-1)//2 == amount+bit
        heights = [0]*e
        ranks = [None]*e
        for j, pos in enumerate(top):
            heights[pos] = 2*K*y
            ranks[pos] = e-high+j
        for pos, r in zip(active+spare, order+other):
            heights[pos] = K
            ranks[pos] = low+r
        it = iter(range(low))
        ranks = [next(it) if x is None else x for x in ranks]
        perm = insert(F, ranks, heights)
        test = bit_distance(perm)
        need = (n*(n+1)-2)//3+2*bit
        shifts = [s for s in range(e+b, n-e-b+1) if s % b in (h, c)]
        assert shifts and all(test(s) == need for s in shifts)
        for s in (shifts[0], shifts[len(shifts)//2], shifts[-1]):
            assert distance(perm, s) == need
        assert distance(perm, b) < need
        print(f"n={n}, {len(shifts)} directed shifts in two classes, all at {need}")


if __name__ == "__main__":
    digits()
    rng = Random(260308322)
    total = sum(identities(p, y, K, rng) for p, y, K in
                ((SEED, 4, 23), (SEED, 5, 22), (OTHER, 4, 22)))
    print(f"{total} exact insertion comparisons, both parities and all remainders")
    actual(SEED, 529, 100, 10, 3, 2, 4, 2, 6)
    actual(OTHER, 1491, 97, 3, 2, 2, 4, 2, 5)
