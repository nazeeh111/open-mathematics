"""Check lifted spectral products and zero-sum triple degrees."""
import json
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

problem = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(problem / "moments"))
from certify import hyperoval_support

sys.path.insert(0, str(problem / "order10"))
from classify import candidates, ideal


def square(coefficients, modulus):
    period = len(coefficients)
    coefficient_bits = 2 * (modulus - 1).bit_length() + period.bit_length()
    width = (coefficient_bits + 7) // 8
    # Space coefficients so integer multiplication has no carries across them.
    source = b"".join(c.to_bytes(width, "little") for c in coefficients)
    packed = int.from_bytes(source, "little")
    product = (packed * packed).to_bytes(2 * len(source), "little")

    def coefficient(i):
        return int.from_bytes(product[width * i:width * (i + 1)], "little")

    return [(coefficient(i) + coefficient(i + period)) % modulus for i in range(period)]


def lifted_products(support, n):
    period = 2**n - 1
    target = 2**(n - 2)
    modulus = 2 * target
    lift = [int(e in support) for e in range(period)]
    squarings = max(n - 3, (n - 2).bit_length())
    for _ in range(squarings):
        lift = square(lift, modulus)
    return [(lift[e] * lift[-e]) % modulus for e in range(period)]


def pair_sums(support, period):
    return Counter((a + b) % period for a, b in combinations(sorted(support), 2))


def spectrum(word, reduction):
    period = len(word)
    powers = []
    value = 1
    for _ in range(period):
        powers.append(value)
        value <<= 1
        if value > period:
            value ^= reduction
    assert value == 1 and len(set(powers)) == period
    support = set()
    ones = [i for i, bit in enumerate(word) if bit == "1"]
    for e in range(period):
        coefficient = 0
        for i in ones:
            coefficient ^= powers[-i * e % period]
        assert coefficient in (0, 1)
        if coefficient:
            support.add(e)
    return support


def main():
    for exponent in (6, 72, 196):
        n = 11
        period = 2**n - 1
        support = {
            e * 2**j % period for e in hyperoval_support(exponent) for j in range(n)
        }
        pairs = pair_sums(support, period)
        degrees = Counter(pairs[-e % period] for e in support)
        assert all(d % 2 == 0 for d in degrees)
        triples = sum(d * count for d, count in degrees.items()) // 3
        assert triples > 0
        products = lifted_products(support, n)
        assert products == [0] + [2**(n - 2)] * (period - 1)
        print(f"hyperoval {exponent}: {triples} triples, degrees {sorted(degrees.items())}")

    n = 7
    cases = json.loads((problem / "dyadic" / "results.json").read_text())
    for case in cases[n - 1]["correlation_failures"]:
        # Polynomial basis modulo X^7 + X + 1.
        support = spectrum(case["sequence"], 0b10000011)
        products = lifted_products(support, n)
        failures = sum(p != 2**(n - 2) for p in products[1:])
        assert failures > 0
        print(f"order-{n} nonideal span word: {failures} nonzero products fail")

    order_ten_ideal = {bits for _, bits in candidates() if ideal(bits)}
    assert order_ten_ideal
    for bits in order_ten_ideal:
        assert all(bits[2 * i % len(bits)] == bit for i, bit in enumerate(bits))
        assert [sum(bits[j::33]) for j in range(33)] == [0] + [16] * 32
    print(f"order-ten projection: {len(order_ten_ideal)} ideal candidates pass")


if __name__ == "__main__":
    main()
