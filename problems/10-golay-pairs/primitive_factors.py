"""Count primitive short assignments for reciprocal Golay factor splits."""
import argparse
from collections import Counter
from even_factors import factors_squarefree, splits, quotient
from golay_support import remainder, star


def one_order(f):
    order = 0
    while f.bit_count() % 2 == 0:
        f = quotient(f, 3)
        order += 1
    return order


def primitive_count(f, atoms):
    d = f.bit_length() - 1
    if d % 2 and one_order(f) != 1:
        return 0
    count = 1 << (d // 2)
    if d % 2 == 0:
        count //= 2
    seen = set()
    for h in atoms:
        if h in seen or remainder(f, h):
            continue
        reciprocal = star(h, h.bit_length())
        seen.update((h,reciprocal))
        codim = h.bit_length()-1
        if h == reciprocal:
            codim //= 2
        power = 1 << codim
        if count % power:
            raise ArithmeticError("inconsistent reciprocal-orbit dimensions")
        count = count // power * (power-1)
    return count


def estimate(n):
    power = n & -n
    odd = n // power
    primes = factors_squarefree((1<<odd)-1)
    counts = Counter()
    by_degree = Counter()
    for p, q in splits(n):
        d = p.bit_length()-1
        counts['original'] += 1 << (d//2)
        c = primitive_count(p, primes)
        counts['primitive'] += c
        if power >= 8 and one_order(q) < 2:
            continue
        counts['after_axis'] += c
        counts['nonempty_splits'] += int(c>0)
        by_degree[d] += c
    return dict(counts), dict(sorted(by_degree.items()))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    print(estimate(parser.parse_args().n))
