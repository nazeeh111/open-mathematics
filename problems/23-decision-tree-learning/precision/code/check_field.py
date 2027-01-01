"""Check the field branch of the project's actual membership sampler."""
from fractions import Fraction
from pathlib import Path
import sys

code = Path(__file__).resolve().parents[2] / "repetition" / "code"
sys.path.insert(0, str(code))
import batches

n, tolerance = 13, Fraction(1, 4)
degree = batches._degree(n, tolerance)
assert n > 2 * degree, "test must use field pairs"
order = 1 << degree
modulus = batches._modulus(degree)
words = list(batches.discrepancy_words((1 << n) - 1, tolerance))
assert len(words) == order**2
sparse = list(batches.discrepancy_words(sum(1 << (2*i) for i in range(n)), tolerance))
assert sparse == [sum(((w >> i) & 1) << (2*i) for i in range(n)) for w in words]

# Independent carryless multiplication using reduction after the product.
def multiply(x, y):
    z = 0
    for i in range(degree):
        if (x >> i) & 1:
            z ^= y << i
    while z >= order:
        z ^= modulus << (z.bit_length() - modulus.bit_length())
    return z

roots = [0] * (1 << n)
for a in range(order):
    powers = [1]
    for i in range(n-1):
        powers.append(multiply(powers[-1], a))
    for z in range(order):
        w = sum((multiply(z, v) & 1) << i for i, v in enumerate(powers))
        assert w == words[a*order + z]
    values = [0]
    for v in powers:
        values += [u ^ v for u in values]
    for mask, value in enumerate(values):
        roots[mask] += value == 0
assert roots[0] == order and max(roots[1:]) <= n-1

histogram = [0] * (1 << n)
for w in words:
    histogram[w] += 1
spectrum = list(histogram)
for i in range(n):
    bit = 1 << i
    for mask in range(1 << n):
        if not mask & bit:
            x, y = spectrum[mask], spectrum[mask | bit]
            spectrum[mask], spectrum[mask | bit] = x+y, x-y
assert spectrum == [order*r for r in roots]

# Deviations in units of one over (sample size times cube size).
faces = worst = 0
def check(a, volume):
    global worst, faces
    if len(a) == 1:
        faces += 1
        worst = max(worst, abs((a[0] << n) - volume * len(words)))
        return
    m = len(a) // 2
    lo, hi = a[:m], a[m:]
    check(lo, volume)
    check(hi, volume)
    check([x+y for x,y in zip(lo,hi)], volume*2)

check(histogram, 1)
assert faces == 3**n
discrepancy = Fraction(worst, len(words) << n)
bias = Fraction(max(roots[1:]), order)
assert discrepancy <= bias <= Fraction(n-1, order) <= tolerance
print(f"{order=}, {modulus=}, samples={len(words)}, unique={len(set(words))}")
print(f"parities={len(roots)}, {faces=}, discrepancy={discrepancy}, bias={bias}")
