"""Tests of the two rare substitutions and projection at a uniform anchor."""
from fractions import Fraction

from exhaust import bits, check, save


def total_data(n, x):
    # Integers index bits from zero. There are n surplus coordinates.
    j = 0
    while (1 << j) < n-j:
        j += 1
    k = x & ((1 << j)-1)
    if k >= n-j:
        return ((x >> j) & 1) ^ ((1 << (j-1)) == n-j)
    return (x >> (j+k)) & 1


def source(z):
    return z >> (1+(z & 1)) & 1


def flips(table, n):
    return [sum(table[x] != table[x ^ (1 << i)] for x in range(1 << n))
            for i in range(n)]


def rare(mode, n):
    D, r, a = 6, 2, 1
    prefix = D-r
    words = 1 << n

    def model(x):
        if mode == "minimum":
            selector = x & 1
            word = (x >> (1+5*selector)) & 31
            return word.bit_count() % 2
        return (x & 63).bit_count() % 2

    def projection(x):
        return (x >> 6) & 7

    def target(x):
        p = x & ((1 << prefix)-1)
        if not p:
            return source(projection(x))
        if mode == "total" and p == (1 << prefix)-1:
            return total_data(n-9, x >> 9)
        return model(x)

    ref = list(map(model, range(words)))
    data = list(map(target, range(words)))
    changed = sum(u != v for u, v in zip(data, ref))
    check(sum(data)*2 == words and sum(ref)*2 == words)
    check(changed == (words >> (prefix+(mode == "minimum"))))
    p, q = flips(ref, n), flips(data, n)
    check(all(abs(i-j) <= 2*changed and j > 0 for i, j in zip(p, q)))
    if mode == "minimum":
        check(min(p) == words >> a and min(q) >= (words >> a)-2*changed)
    else:
        check(sum(p) == D*words and sum(q) >= D*(words-2*changed))

    # Perturb the returned labels exclusively on the exceptional branch.
    # Across all raw error sets, restriction attains the amplification bound.
    cubes = [x for x in range(words) if x & ((1 << prefix)-1) == 0]
    aux = sorted({x & ~(7 << 6) for x in cubes})
    check(len(cubes) == words >> prefix)
    check(len(aux)*8 == len(cubes))
    tight = mixed = 0
    for subset in range(256):
        for vary in (False, True):
            count = total = 0
            for j, u in enumerate(aux):
                lost = 0
                for raw in range(8):
                    x = u | (raw << 6)
                    check(target(x) == source(raw))
                    wrong = (subset >> raw & 1) and (not vary or j % 2)
                    out = data[x] ^ int(bool(wrong))
                    lost += out != source(raw)
                    count += out != data[x]
                total += Fraction(lost, 8)
            check(total/len(aux) == 2**prefix * Fraction(count, words))
            if vary:
                mixed += 1
            else:
                tight += 1
    return dict(target=mode, n=n, depth=D, child_depth=r, labels=words,
                event_size=len(cubes), changed=changed, influences=q, auxiliary_freezes=len(aux),
                tight_error_sets=tight, varying_freeze_tests=mixed)


def submasks(m):
    v = m
    while True:
        yield v
        if not v:
            return
        v = (v-1) & m


def optimum(n, table, radix):
    """Bellman minimum, multiplied by radix^free. Index by disagreeing label."""
    choices = (1 << n)-1
    out = {}
    for m in range(choices, -1, -1):
        for v in submasks(m):
            if m == choices:
                out[m, v] = table[v], 1-table[v]
                continue
            best = [radix**n]*2
            for j in bits(choices ^ m):
                i = 1 << j
                for z in (0, 1):
                    l = out[m | i, v][z]
                    r = out[m | i, v | i][z]
                    best[z] = min(best[z], l+r+(radix-2)*min(l, r))
            out[m, v] = tuple(best)
    return out


def local_transfer():
    # 2 address bits, 2 tags and 6 cycle bits. Pick the opposite copy.
    # The copies each use 3 bits. A window consists of one cycle bit.
    n, m = 10, 6

    def project(x):
        start = x & 3
        pos = 4+(start % m)
        offset = 7 if start < 3 else 4
        tag = 2+start.bit_count()%2
        return pos, tag, offset

    def target(x):
        w, t, start = project(x)
        return ((x >> w) ^ (x >> t) ^ source((x >> start) & 7)) & 1

    table = [target(x) for x in range(1 << n)]
    check(sum(table) == 1 << (n-1))
    check(all(v == 1 << (n-1) for v in flips(table, n)[:4]))
    check(min(flips(table, n)) > 0)

    trials = free_parities = nonzero = tight = 0
    for base in (2, 3):
        f = optimum(3, list(map(source, range(8))), base)
        g = optimum(n, table, base)
        for x in range(1 << n):
            w, t, start = project(x)
            y = (x >> start) & 7
            for mask in range(1 << n):
                fixed = (mask >> start) & 7
                e = f[fixed, fixed & y][source(y)]
                u = g[mask, mask & x][table[x]]
                last = not (mask >> t & mask >> w & 1)
                requests = (3 & ~mask).bit_count()+last
                # source error <= base^requests * target error
                left = e * base**(n-mask.bit_count())
                right = u * base**(3-fixed.bit_count()+requests)
                check(left <= right, "completion transfer")
                free_parities += int(last)
                nonzero += int(bool(e))
                tight += int(bool(e) and left == right)
                trials += 1
    check(trials == 2*4**n and free_parities and nonzero and tight)
    p = Fraction(13, 20)
    majority = 3*p*p-2*p*p*p
    check(majority > Fraction(2, 3))
    return dict(n=n, coordinates=flips(table, n), trials=trials, free_parity=free_parities,
                nonzero=nonzero, positive_equalities=tight, majority=str(majority))


if __name__ == "__main__":
    results = dict(rare=[rare("minimum", 11), rare("total", 11), rare("total", 12)],
                   projection=local_transfer())
    print(results["projection"])
    save(__file__, results)
