"""Exact and weak compilation from a realizing binary tree, using integer coefficients.

A bit has a nonnegative integer index. Trees are 0, 1, or (index, low, high).
Polynomial monomials are integer bit masks. The input tree may repeat tests.
The accuracy parameter r is the number of final tests allowed off the rule,
with r=0 requesting exact labels. This module requires no truth table.
"""


def query(t, x):
    while isinstance(t, tuple):
        t = t[1 + ((x >> t[0]) & 1)]
    return t


def measure(t):
    if not isinstance(t, tuple):
        return 0, 1
    d, a = measure(t[1])
    e, b = measure(t[2])
    return 1 + max(d, e), a + b


def restrict(t, i, value):
    if not isinstance(t, tuple):
        return t
    if t[0] == i:
        return restrict(t[1 + value], i, value)
    return (t[0], restrict(t[1], i, value), restrict(t[2], i, value))


def expand(t):
    """Multilinearize the leaf expansion over the integers."""
    if not isinstance(t, tuple):
        if t not in (0, 1):
            raise ValueError("non-Boolean leaf")
        return {0: 1} if t else {}
    i, left, right = t
    a, b = expand(left), expand(right)
    out = dict(a)
    for source, factor in ((b, 1), (a, -1)):
        for mask, coefficient in source.items():
            m = mask | (1 << i)
            out[m] = out.get(m, 0) + factor * coefficient
    return {m: x for m, x in out.items() if x}


def degree(poly):
    return max((m.bit_count() for m in poly), default=0)


def eligible(poly, H=2, char=0):
    """char=0 or a prime; the bit mask is the union of eligible variables."""
    terms = (poly if not char else
             {m: z for m, z in poly.items() if z % char})
    d = degree(terms)
    out = 0
    for m in terms:
        if H * m.bit_count() >= d:
            out |= m
    return out


def prime_factors(n):
    n = abs(n)
    i = 2
    while i*i <= n:
        if n % i == 0:
            yield i
            while n % i == 0:
                n //= i
        i += 1
    if n > 1:
        yield n


def any_field(poly, H):
    """All other characteristics have the same support as characteristic zero."""
    out = eligible(poly, H)
    for p in {p for z in poly.values() for p in prime_factors(z)}:
        out |= eligible(poly, H, p)
    return out


def signed_product(mask, positive):
    """Label with the sign of +/- the product of 2*x_i-1 on this mask."""
    if not mask:
        return int(positive)
    bit = mask & -mask
    return (bit.bit_length() - 1,
            signed_product(mask ^ bit, not positive),
            signed_product(mask ^ bit, positive))


def compile_tree(tree, H=2, r=0):
    """Return (tree, number of skips during simulations).

    Use the original tree at each restart with exactly the actual pins.
    The other tree has additionally followed zero on free skipped tests.
    """
    if H < 1 or r < 0:
        raise ValueError("require H >= 1 and r >= 0")
    skipped = 0

    def restart(actual):
        p = expand(actual)
        d = degree(p)
        if not d:
            return p.get(0, 0)
        if d <= r:
            m = min(m for m in p if m.bit_count() == d)
            return signed_product(m, p[m] > 0)
        return phase(actual, actual, (d + H - 1) // H)

    def phase(actual, aux, k):
        nonlocal skipped
        p = expand(actual)
        high = {m: z for m, z in p.items() if m.bit_count() >= k}
        assert high == {m: z for m, z in expand(aux).items()
                        if m.bit_count() >= k}
        if not high:
            return restart(actual)
        i = aux[0]
        if not any(m & (1 << i) for m in high):
            skipped += 1
            return phase(actual, restrict(aux, i, 0), k)
        assert eligible(p, H) & (1 << i)
        return (i, *(phase(restrict(actual, i, b), restrict(aux, i, b), k)
                     for b in (0, 1)))

    return restart(tree), skipped


def example(m=6):
    """Four m-bit ANDs and two address bits, queried address first."""
    if m < 1:
        raise ValueError("empty groups")

    def branch(a):
        t = 1
        order = [*range(a*m, a*m + m)]
        order.extend(i for i in range(4*m) if i // m != a)
        for i in reversed(order):
            t = (i, int(i // m == a), t)
        return t

    return (4*m, (4*m+1, branch(0), branch(2)),
            (4*m+1, branch(1), branch(3)))
