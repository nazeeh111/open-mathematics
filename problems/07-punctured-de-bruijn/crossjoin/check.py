"""Check the four-point classification and separated-cluster reconstruction."""
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm


def convolution(a, b, period):
    product = set()
    for i in a:
        for j in b:
            product.symmetric_difference_update({(i + j) % period})
    return product


def recover(errors, taps, period):
    choices = {}
    for a in errors:
        choices[a] = next((j, (2*a-j) % period) for j in sorted(taps)
                          if (2*a-j) % period in errors)
    clusters = {}
    common_denominator = 1
    for a in errors:
        digits = []
        visited = {}
        vertex = a
        while vertex not in visited:
            visited[vertex] = len(digits)
            digit, vertex = choices[vertex]
            digits.append(digit)
        tail_length = visited[vertex]
        offset = Fraction(0)
        for digit in reversed(digits[tail_length:]):
            offset = (offset + digit) / 2
        offset /= 1 - Fraction(1, 2**(len(digits)-tail_length))
        for digit in reversed(digits[:tail_length]):
            offset = (offset + digit) / 2
        center = (a-offset) % period
        common_denominator = lcm(common_denominator, (center / period).denominator)
        clusters.setdefault(center, set()).add(offset)
    assert common_denominator <= 2**len(errors)
    assert common_denominator * 2 * max(taps) < period
    assert all(v == taps for v in clusters.values())
    return {int(t) for t in clusters if t.denominator == 1}


def check_four_points():
    cases = 0
    examples = []
    for period in range(5, 52, 2):
        survivors = 0
        for triple in combinations(range(1, period), 3):
            support = {0, *triple}
            if convolution(support, {-i for i in support}, period):
                continue
            cases += 1
            survivors += 1
            assert period // gcd(period, *triple) == 7
        if survivors:
            examples.append((period, survivors))
    print(f"Four-point supports containing zero, odd periods 5–51: {cases}; {examples}")


def check_recovery():
    n = 16
    period = 2**n - 1
    taps = {0, 1, 3, 12, 16}
    # An altered register word with one or two doubling-invariant error centers.
    for centers in ({0}, {period//3, 2*period//3}):
        errors = convolution(taps, centers, period)
        assert 2*n*2**len(errors) < period
        assert convolution(errors, errors, period) == convolution(taps, errors, period)
        assert recover(errors, taps, period) == centers
        print(f"Defect {len(errors)}: recovered {sorted(centers)}")


if __name__ == "__main__":
    check_four_points()
    check_recovery()
