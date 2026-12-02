"""Classify all reflected four-term filter ratios over F5 by exact finite prefixes."""
from fractions import Fraction
from functools import lru_cache
from itertools import product

RADIUS = 6
SYMBOLS = ((0, 0), (1, 1), (1, -1), (-1, 1), (-1, -1))


def sample_slopes(radius):
    """Each singleton breakpoint and a mediant in each open interval."""
    bound = 2 * radius + 1
    cuts = sorted({Fraction(i, j) for j in range(1, bound + 1)
                   for i in range(j + 1)})
    samples = set(cuts[1:-1])
    for left, right in zip(cuts, cuts[1:]):
        samples.add(Fraction(left.numerator + right.numerator,
                             left.denominator + right.denominator))
    return sorted(samples)


def refinement(c, b, root):
    w = (1, c, b, root)
    action = [[(v * a - root * u * t) % 5 for a, t in SYMBOLS]
              for u, v in zip(w, reversed(w))]
    allowed = []
    for letters in product(range(5), repeat=4):
        if sum(values[k] for values, k in zip(action, letters)) % 5 == 0:
            allowed.append(tuple(1 << k for k in letters))

    @lru_cache(None)
    def refine(domains):
        projections = [0] * 4
        for letters in allowed:
            if all(bit & domain for bit, domain in zip(letters, domains)):
                for pos, bit in enumerate(letters):
                    projections[pos] |= bit
        return tuple(projections)

    return refine


def prefix_possible(r, s, radius, refine):
    ks = {i * r + j * s for i in range(-radius, radius + 1)
          for j in range(-radius, radius + 1)}
    equations = [(k, k-r, k-s, k-r-s) for k in sorted(ks) if k >= 0]
    labels = sorted({k for row in equations for k in row})
    index = {k: j for j, k in enumerate(labels)}
    rows = [tuple(index[k] for k in row) for row in equations]
    by_column = [[] for _ in labels]
    for j, row in enumerate(rows):
        for v in row:
            by_column[v].append(j)

    def search(domains, pending):
        while pending:
            row = rows[pending.pop()]
            updated = refine(tuple(domains[v] for v in row))
            if not updated[0]:
                return False
            for v, domain in zip(row, updated):
                if domain != domains[v]:
                    domains[v] = domain
                    pending.update(by_column[v])
        choices = [(mask.bit_count(), v) for v, mask in enumerate(domains)
                   if mask.bit_count() > 1]
        if not choices:
            return True
        _, v = min(choices)
        for symbol in range(5):
            bit = 1 << symbol
            if domains[v] & bit:
                child = domains.copy()
                child[v] = bit
                if search(child, set(by_column[v])):
                    return True
        return False

    # A normalized positive word repeated past the largest sampled index
    # has a zero pair at negative indices and starts with (+1,+1).
    domains = [1 if k < 0 else 2 if k == 0 else 30 for k in labels]
    return search(domains, set(range(len(rows))))


if __name__ == '__main__':
    slopes = sample_slopes(RADIUS)
    assert len(slopes) == 115
    for root in (2, 3):
        for magnitude in (1, 2):
            for c, b in product((magnitude, -magnitude), repeat=2):
                refine = refinement(c, b, root)
                admitted = [str(x) for x in slopes
                            if prefix_possible(x.numerator, x.denominator, RADIUS, refine)]
                print(root, c, b, len(slopes), admitted)
                assert not admitted
    from low_degree import graph
    from global_filters import positive_word, verify_word
    from filter_blocks import gcd, golay

    for root in (2, 3):
        for c, b in product(range(1, 5), repeat=2):
            if (c*c - b*b) % 5 == 0 or c*b % 5 == root:
                continue
            # Same-magnitude cases were excluded above. A mixed case with
            # c*b == root factors into two binomials, one reciprocal up to sign.
            refine = refinement(c, b, root)
            admitted = [x for x in slopes
                        if prefix_possible(x.numerator, x.denominator, RADIUS, refine)]
            expected = ({Fraction(1, 3), Fraction(2, 3)} if c in (1, 4) else
                        {Fraction(1, 3), Fraction(1, 4)})
            assert set(admitted) == expected
            for x in admitted:
                r, s = x.numerator, x.denominator
                w = [0] * (r + s + 1)
                w[0], w[r], w[s], w[-1] = 1, c, b, root
                assert gcd(w, w[::-1], 5) == (1,)
                word = positive_word(graph(tuple(w), 5, root))
                assert len(word) == 10
                verify_word(word, w, 5, root)
                golay(*zip(*word))
            print(root, c, b, len(slopes), [str(x) for x in admitted])
