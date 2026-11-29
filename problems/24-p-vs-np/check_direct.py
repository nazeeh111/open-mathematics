"""Exact finite checks for the direct retrieval cut. Uses only the standard library."""

from fractions import Fraction
from itertools import permutations, product
from math import factorial


def low_bits(k):
    return (1 << k) - 1


def check_partitions():
    # Six centers in 512 dimensions. Complement pairs give exact bucket size 3.
    # λ=1/8, hence the radius in unnormalized coordinates is uniform on [8,16].
    width = 512
    all_bits = low_bits(width)
    checks = 0
    strict_padding_losses = 0
    for middle in (0, 2, 4):
        base = [0, low_bits(middle), low_bits(13)]
        addresses = base + [x ^ all_bits for x in base]
        assert all(sum((x >> i) & 1 for x in addresses) == 3 for i in range(width))
        for reader, near_radius in product([0, low_bits(3), low_bits(7), low_bits(200)], [2, 4]):
            near = [x for x in addresses if (x ^ reader).bit_count() <= near_radius]
            successes = 0
            sufficient = Fraction(0)
            orders = list(permutations(range(len(addresses))))
            for radius in range(8, 16):
                # All distances and the near radius are integers, so this represents
                # the entire unit interval except a null set of tie boundaries.
                inner = sum((x ^ reader).bit_count() <= radius-near_radius for x in addresses)
                outer = sum((x ^ reader).bit_count() <= radius+near_radius for x in addresses)
                if near:
                    assert 1 <= inner <= outer <= 6
                    sufficient += Fraction(inner, outer) / 8
                else:
                    sufficient += Fraction(1, 8)
                for order in orders:
                    def owner(point):
                        return next(i for i in order if (point ^ addresses[i]).bit_count() <= radius)
                    if not near or all(owner(x) == owner(reader) for x in near):
                        successes += 1
            actual = Fraction(successes, 8 * factorial(len(addresses)))
            assert actual >= sufficient
            # 16ρ/λ = near_radius / 4. Test without logarithms or rounding.
            assert sufficient**4 * 6**near_radius >= 1
            strict_padding_losses += actual < 1
            checks += 1
    assert strict_padding_losses
    return checks, strict_padding_losses


def check_matching():
    # For every target in K4, omit the target or select a requesting incident edge.
    cases = 0
    for choices in product(range(4), repeat=4):
        pairs = [(target, partner) for target, partner in enumerate(choices) if target != partner]
        remaining = pairs[:]
        matched = []
        while remaining:
            edge = remaining[0]
            matched.append(edge)
            remaining = [p for p in remaining if set(p).isdisjoint(edge)]
        assert len(set(v for pair in matched for v in pair)) == 2 * len(matched)
        assert len(pairs) <= 6 * len(matched)
        cases += 1
    return cases


if __name__ == "__main__":
    count, losses = check_partitions()
    print(f"{count} exact padding probabilities ({losses} below one); {check_matching()} matching cases.")
