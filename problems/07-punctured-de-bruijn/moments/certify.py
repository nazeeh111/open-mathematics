"""Cyclotomic gcd certificates for the shortest odd-intersection obstruction."""
from itertools import combinations
from functools import reduce
from operator import xor
from math import gcd as integer_gcd


def polynomial_remainder(a, b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def gcd(a, b):
    while b:
        a, b = b, polynomial_remainder(a, b)
    return a


def quotient(a, b):
    value = 0
    while a and a.bit_length() >= b.bit_length():
        shift = a.bit_length() - b.bit_length()
        value |= 1 << shift
        a ^= b << shift
    assert a == 0
    return value


def cyclotomic(period):
    factors = {}
    for d in range(1, period+1):
        if period % d:
            continue
        poly = (1 << d) | 1
        for e, factor in factors.items():
            if d % e == 0:
                poly = quotient(poly, factor)
        factors[d] = poly
    return factors[period]


def moment(offsets, spectrum, period):
    # Dynamic programming on total field exponent and exponent of the primitive
    # root of unity. The bitset stores polynomials modulo X^period - 1.
    states = {0: 1}
    mask = (1 << period) - 1
    for offset in offsets:
        updated = {}
        for e in spectrum:
            shift = offset * e % period
            for current, polynomial in states.items():
                degree = (current + e) % period
                rotated = ((polynomial << shift) & mask) | (polynomial >> (period-shift))
                updated[degree] = updated.get(degree, 0) ^ rotated
        states = {key: value for key, value in updated.items() if value}
    return states.get(0, 0)


def certificate(n, representatives):
    period = 2**n-1
    spectrum = sorted({e*2**j % period for e in representatives for j in range(n)})
    sums = {0}
    for size in range(1, n+1):
        sums = {(total+e) % period for total in sums for e in spectrum}
        if 0 in sums:
            break
    assert size < n
    remaining = cyclotomic(period)
    print(f"n={n}, support={representatives}, shortest zero sum={size}")
    # A simultaneous translation of the offsets leaves the moment unchanged.
    for later in combinations(range(1,n), size-1):
        offsets = (0, *later)
        divisor = gcd(remaining, moment(offsets, spectrum, period))
        if divisor != remaining:
            print(f"  offsets {offsets}: primitive roots remaining {divisor.bit_length()-1}")
        remaining = divisor
        if remaining == 1:
            return
    raise AssertionError("shortest moments do not exclude every decimation")


def hyperoval_support(exponent):
    n, period = 11, 2047
    # Polynomial basis modulo X^11 + X^2 + 1.
    powers = []
    value = 1
    for _ in range(period):
        powers.append(value)
        value <<= 1
        if value > period:
            value ^= 2053
    assert value == 1 and len(set(powers)) == period
    image = {0} | {x ^ powers[i*exponent % period] for i, x in enumerate(powers)}
    ones = [i for i, x in enumerate(powers) if x not in image]
    assert len(ones) == 1024
    bits = sum(1 << i for i in ones)
    mask = (1 << period)-1
    for t in range(1, period//2+1):
        shift = ((bits << t) & mask) | (bits >> (period-t))
        assert (bits ^ shift).bit_count() == 1024
    odd_units = []
    for u in range(1, period):
        if integer_gcd(u, period) != 1:
            continue
        common = bits
        for offset in (u, (2*u) % period):
            rotated = (bits >> offset) | ((bits << (period-offset)) & mask)
            common &= rotated
        if common.bit_count() % 2:
            odd_units.append(u)
    expected_even, expected_first = {6: (792, 1), 72: (1012, 1), 196: (924, 7)}[exponent]
    assert (1936-len(odd_units), odd_units[0]) == (expected_even, expected_first)
    reps = []
    for e in range(1,period):
        orbit = {e * 2**j % period for j in range(n)}
        if e != min(orbit):
            continue
        coefficient = reduce(xor, (powers[-i*e % period] for i in ones), 0)
        assert coefficient in (0,1)
        if coefficient:
            reps.append(e)
    return tuple(reps)


if __name__ == "__main__":
    certificate(11, (1, 33, 49))
    certificate(11, (1, 17, 121, 137, 143))
    for exponent in (6, 72, 196):
        print(f"Hyperoval image, exponent {exponent}")
        certificate(11, hyperoval_support(exponent))
