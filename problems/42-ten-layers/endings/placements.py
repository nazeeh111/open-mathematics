"""Check the alternative description by compositions and the placement count."""
from collections import Counter
from itertools import permutations

from endings import backward, catalogue, profiles, require, rows


def pieces(n):
    """Build the possible sets of positive links, forgetting multiplicities."""
    require(n >= 4, 'use the exceptional lists at smaller widths')

    def visit(u, start, on, cut):
        for width in range(3, n-u+1):
            stop = u + width
            if width == 3 and ((u == 0 and start == 2) or
                               (stop == n and start == 1)):
                continue
            last = start if width % 2 == 0 else 3 - start
            f = on
            v = cut
            for j in range(1, width):
                if j % 2 != start % 2:
                    f |= 1 << (j+u)
                else:
                    v |= 1 << (j+u)
            if stop == n:
                yield f, v
            else:
                yield from visit(stop, 3-last, f, v)

    for b in (1, 2):
        yield from visit(0, b, 0, 0)


def transport(x, p):
    y = 0
    while x:
        b = x & -x
        x -= b
        y |= 1 << p[b.bit_length()-1]
    return y


def compare_orders(n, w):
    """Each permutation preserving the full sorted chain has a known multiplicity."""
    v, f = rows(w)
    domain = backward(n, v, f)
    order = set((1 << n)-(1 << j) for j in range(n+1))

    def group(p):
        return frozenset(transport(y, p) for y in domain)

    # Permutations act here on the acceptable set, so we use the inverse convention.
    images = Counter()
    for p in permutations(range(n)):
        if all(transport(x, p) in domain for x in order):
            inv = [0] * n
            for a, b in enumerate(p):
                inv[b] = a
            images[group(inv)] += 1
    fixed = set()
    for mask in range(1 << len(f)):
        p = list(range(n))
        for k, (i, j) in enumerate(f):
            if mask & (1 << k):
                p[i], p[j] = j, i
        fixed.add(group(p))
    multiplicity = 1 << (len(v) + w.count('2') + w.count('D'))
    require(images == Counter({y: multiplicity for y in fixed}), 'permutation counts')


def counts(limit):
    # Coefficients of 1/(1-x-x^3) and 1/(1+x-x^3).
    a = [1]
    b = [1]
    for k in range(1, limit+1):
        a.append(a[k-1] + (a[k-3] if k >= 3 else 0))
        b.append(-b[k-1] + (b[k-3] if k >= 3 else 0))
    return {n: 2*a[n-4]+sum(a[j]*b[n-10-j] for j in range(n-9))
            for n in range(4, limit+1)}


def check():
    series = counts(18)
    for n in range(4, 19):
        result = list(pieces(n))
        require(len(set(result)) == len(result) == series[n] and set(result) == profiles(n),
                f'composition coverage at {n}')
    for n in range(1, 9):
        for w in catalogue(n):
            compare_orders(n, w)
    print('Compositions through width 18 and placement counts through width 8 passed.')


if __name__ == '__main__':
    check()
