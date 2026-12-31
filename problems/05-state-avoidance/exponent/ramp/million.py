#!/usr/bin/env python3
"""A million-state example of the interval construction. No external packages."""
from array import array
from math import isqrt


def gate(p, length):
    """Return the first letter on the chain, guard ring and outer ring in order."""
    m = 4*p*p
    B = 4*m-4*p
    D = 2*B+p
    start = length+D
    out = array('I', range(1, length+1))
    out.extend(start if u <= B and u+m >= B+p else 0 for u in range(D))
    for i in range(D):
        if B <= i < B+p:
            out.append(0)
        else:
            x = i if i < B else i-p
            skips = min(8*p, max(0, x-(B-m))//p)
            out.append(start+(x+skips) % m)
    return out, m, D


def example(n):
    assert n >= 257
    p = isqrt((n-1)//64)
    assert 64*p*p < n <= 64*(p+1)**2
    L = n-(64*p*p-14*p)
    a, m, D = gate(p, L)
    assert L > 0 and len(a) == n and max(a) < n

    # b fixes the chain and advances both rings. A run b^u is one modular
    # addition on each ring. The next a returns us to the first gate image.
    def block(x, u):
        if x < L:
            return a[x]
        base = L if x < L+D else L+D
        return a[base+(x-base+u) % D]

    # Start with all n states. Compute the image of a, then power the map
    # H(2m) = b^(2m) a by squaring. The compressed indices name actual states.
    R = sorted(set(a))
    assert R == list(range(L+1))+list(range(L+D, L+D+m))
    index = {x: j for j, x in enumerate(R)}
    power = [index[block(x, 2*m)] for x in R]
    live = set(range(len(R)))
    remaining = p
    while remaining:
        if remaining % 2:
            live = {power[y] for y in live}
        remaining //= 2
        if remaining:
            power = [power[y] for y in power]
    image = {block(R[y], 3*m-p) for y in live}
    assert image and 0 not in image

    lower = p*(2*m-4*p)
    upper = 1+p*(2*m+1)+(3*m-p+1)
    assert upper == 2*p*m+3*m+2
    assert n**3 <= (64*(lower+n))**2
    assert (64*max(0, upper-n))**2 <= n**3
    return lower, upper, len(image)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    n = 1_000_001
    lower, upper, survivors = example(n)
    assert (lower, upper) == (15_562_500, 15_812_502)
    print(f'{n:,} states. Target 0.')
    print(f'The interval theorem excludes every word shorter than {lower:,} letters.')
    print(f'Witness replayed from all states in {upper:,} letters.')
    print(f'{survivors:,} distinct outputs. None is 0.')
