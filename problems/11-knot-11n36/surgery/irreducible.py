"""Verify that the degree-48 integral Alexander polynomial is irreducible."""
from torsion import CANDIDATE

PRIME = 7


def trim(polynomial):
    while polynomial and not polynomial[-1]:
        polynomial.pop()
    return polynomial


def remainder(first, second):
    out = [a % PRIME for a in first]
    second = [a % PRIME for a in second]
    inverse = pow(second[-1], -1, PRIME)
    while len(out) >= len(second):
        factor = out[-1] * inverse % PRIME
        shift = len(out) - len(second)
        for j, coefficient in enumerate(second):
            out[j + shift] = (out[j + shift] - factor * coefficient) % PRIME
        trim(out)
    return out


def multiply(first, second, polynomial):
    out = [0] * (len(first) + len(second) - 1)
    for i, a in enumerate(first):
        for j, b in enumerate(second):
            out[i+j] = (out[i+j] + a*b) % PRIME
    return remainder(trim(out), polynomial)


def power(first, exponent, polynomial):
    result = [1]
    while exponent:
        if exponent % 2:
            result = multiply(result, first, polynomial)
        first = multiply(first, first, polynomial)
        exponent //= 2
    return result


def gcd_degree(first, second):
    while second:
        first, second = second, remainder(first, second)
    return len(first) - 1


def monic_remainder(first, second):
    out = first.copy()
    while len(out) >= len(second):
        factor = out[-1]
        shift = len(out) - len(second)
        for i, coefficient in enumerate(second):
            out[i + shift] -= factor * coefficient
        trim(out)
    return out


def main():
    polynomial = CANDIDATE[:0:-1] + CANDIDATE
    assert len(polynomial) - 1 == 48 and polynomial[-1] == 1
    frobenius = [0, 1]
    checks = {}
    for iteration in range(1, 49):
        frobenius = power(frobenius, PRIME, polynomial)
        if iteration in (16, 24, 48):
            difference = frobenius + [0] * max(0, 2 - len(frobenius))
            difference[1] = (difference[1] - 1) % PRIME
            checks[iteration] = gcd_degree(polynomial, trim(difference))
    # The primes dividing 48 are 2 and 3, so these are the Rabin criteria.
    assert checks == {16: 0, 24: 0, 48: 48}
    print("Degrees of gcd(F, x^(7^i)-x) for i=16,24,48:", checks)

    assert sum(a * (-1)**i for i, a in enumerate(polynomial)) == 17
    phi34 = [(-1)**i for i in range(17)]
    residue = monic_remainder(polynomial, phi34)
    assert residue == [3, -5, 4, -3, 2, -2, 4, -5, 4, -2, 2, -3, 4, -5, 3]
    print("Remainder modulo Phi_34:", residue)


if __name__ == "__main__":
    main()
