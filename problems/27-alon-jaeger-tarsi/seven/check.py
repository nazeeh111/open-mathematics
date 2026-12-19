"""Independent finite checks for the one-frequency argument.

Requires only Python 3.11+. All assertions use integers. Cyclotomic
equalities take place in Z[x]/(1+x+...+x^(p-1)). The rank tests use
finite fields to certify a nonzero minor of an integer matrix.
"""

from itertools import product
from math import comb
from random import Random


def require(predicate, detail):
    if not predicate:
        raise ArithmeticError(detail)


def powers(p, n, negative):
    # Expansion of (Z +/- Z^-1)^n with exponents modulo p.
    out = [0] * p
    for i in range(n + 1):
        out[(n - 2 * i) % p] += (-1 if negative and i % 2 else 1) * comb(n, i)
    return out


def moments(p):
    h = p // 2
    count = 0
    for k in range(2 * h - 1):
        # Clear the common nonzero factors i^-k and 2^(2-2h).
        s, c = powers(p, k, True), powers(p, 2 * h - 2 - k, False)
        center = [0] * p
        for i, x in enumerate(s):
            for j, y in enumerate(c):
                center[(1 + i + j) % p] += x * y
        for b in range(1, p):
            total = [0] * p
            for a, i in product(range(p), repeat=2):
                total[a * b * i % p] += center[i]
            require(len(set(total)) == 1, (p, b, k, total))
            count += 1
    # The sine addition formula distinguishes the tangent nodes.
    require(all((2 * i) % p for i in range(1, p)), p)
    return count


def prime(p):
    return p >= 2 and all(p % j for j in range(2, p) if j * j <= p)


def all_matrices_seven():
    # A translation of the input reduces arbitrary input exclusions to zero.
    # Count the admissible points off each line. More than p such points
    # ensure that no further line can cover the remaining set.
    p = 7
    F = range(p)
    directions = [(1, t) for t in F] + [(0, 1)]
    forms = [[(a * x + b * y) % p for x, y in product(F, repeat=2)]
             for a, b in directions]
    valid = [[p * i + j for j in range(1, p)] for i in range(1, p)]
    inputs = sum(valid, [])
    lines = []
    for f in forms:
        for c in F:
            lines.append(sum(1 << i for i in range(49) if f[i] == c))
    seen = set()
    orders, tested, smallest = 0, 0, p * p
    for a, b, c, d in product(F, repeat=4):
        if (a * d - b * c) % p == 0:
            continue
        orders += 1
        xval = [(a * (i // p) + b * (i % p)) % p for i in inputs]
        yval = [(c * (i // p) + d * (i % p)) % p for i in inputs]
        first, second = [], []
        for t in F:
            first.append(sum(1 << i for i, x in zip(inputs, xval) if x != t))
            second.append(sum(1 << i for i, y in zip(inputs, yval) if y != t))
        for u, v in product(first, second):
            tested += 1
            keep = u & v
            seen.add(keep)
            smallest = min(smallest, keep.bit_count())
    require((orders, tested, smallest) == (2016, 98784, 24), (orders, tested, smallest))
    # At most 14 points can be covered by two lines, parallel or otherwise.
    require(smallest > 2 * p, smallest)
    for keep in seen:
        for line in lines:
            require((keep & ~line).bit_count() > p, (keep, line))
    return orders, tested, smallest, len(seen)


def vector(values, prime_modulus):
    v = [1]
    for a in values:
        v.extend([(x * a) % prime_modulus for x in v])
    return v


def insert(rows, v, modulus):
    # Store each entry in its own 32-bit lane of an integer. Start with
    # t multiples of the modulus in each lane, enough to subtract every
    # earlier reduced row once with a multiplier smaller than modulus.
    # Thus there is neither a carry nor a borrow between lanes.
    t = len(v) * modulus
    require((t + 1) * modulus < 2**32, modulus)
    packed = sum((a + t * modulus) << (32 * i) for i, a in enumerate(v))
    mask = 2**32 - 1
    for i in range(len(v)):
        x = ((packed >> (32 * i)) & mask) % modulus
        if not x:
            continue
        if i not in rows:
            inv = pow(x, -1, modulus)
            rows[i] = sum(((((packed >> (32 * j)) & mask) * inv) % modulus)
                          << (32 * j) for j in range(i, len(v)))
            return
        packed -= x * rows[i]


def sample_cover():
    # This affine example and its parameter choice came from the independent
    # review. Each triple gives the two normal entries and the right hand side.
    forms = [(1, 2, 4), (0, 1, 0), (1, 1, 4), (1, 1, 1),
             (1, 3, 2), (1, 3, 1), (1, 1, 2), (1, 3, 4)]
    p, modulus = 5, 1009
    require(prime(modulus), modulus)
    E = range(len(forms))
    F = range(p)
    points = list(product(F, repeat=2))
    private = {}
    for x, y in points:
        hits = [i for i, (a, b, t) in enumerate(forms) if (a * x + b * y - t) % p == 0]
        require(hits, ("uncovered", x, y))
        if len(hits) == 1:
            private[hits[0]] = (x, y)
    require(len(private) == len(E), private)
    n = 0
    for j in E:
        x, y = private[j]
        I = [i for i in E if i != j]
        a, b, _ = forms[j]
        for u, v in points:
            if (a * u + b * v) % p:
                require(any((forms[i][0] * (x - u) + forms[i][1] * (y - v)
                             - forms[i][2]) % p == 0 for i in I), (j, u, v))
        rows = {w: {} for w in points}
        parameters = [[pow(5 * i + a + 2, 7, modulus) for a in F] for i in I]
        # Each retained pivot exhibits one more independent tensor column.
        # Stop filling a fibre once it has the entire ambient dimension.
        words = list(product(F, repeat=len(I)))
        Random(1729 + j).shuffle(words)
        for word in words:
            target = tuple(sum(forms[i][k] * a for i, a in zip(I, word)) % p
                           for k in range(2))
            space = rows[target]
            if len(space) < 128:
                col = vector([t[a] for t, a in zip(parameters, word)], modulus)
                insert(space, col, modulus)
            if all(len(r) == 128 for r in rows.values()):
                break
        for w, r in rows.items():
            require(len(r) == 128, (j, w, len(r)))
            n += 1
    return n


def main():
    primes = [p for p in range(3, 32, 2) if prime(p)]
    print("Cyclotomic moments", sum(map(moments, primes)), "at primes", *primes)
    print("Matrices, affine cases, minimum admissible size, distinct sets", *all_matrices_seven())
    print("Full-rank deletion fibres over F5, verified modulo 1009", sample_cover())


if __name__ == "__main__":
    main()
