"""Exercise the width-four reduction and the failure witnesses for sparse layers."""

from functools import lru_cache
from itertools import product
from random import Random

from affine_projections import (Formula, width_four, width_five, width_four_prime_test,
                                width_four_two_factors)
from audit_affine_projections import explicit, propagate, step, table_clauses, truth


def extreme(mask: int, right: bool) -> int:
    return 1 << (mask.bit_length() - 1) if right else mask & -mask


def two_witness(rows: tuple[int, ...]) -> bool:
    """Look for an empty row, a missing step or a blocked side."""
    if not all(rows):
        return True
    for i in range(len(rows) - 1):
        first = step(rows[i], rows[i + 1])
        if first == 0:
            return True
        if first == rows[i + 1]:
            continue
        right = first == extreme(rows[i + 1], True)
        for u in range(i + 1, len(rows) - 1):
            if rows[u].bit_count() != 2:
                break
            dest = step(extreme(rows[u], right), rows[u + 1])
            if not dest:
                return True
            if dest & extreme(rows[u + 1], not right):
                break
    return False


@lru_cache(maxsize=8192)
def fail(rows: tuple[int, ...]) -> bool:
    """Replay the two extreme deletions and the prefixes visiting both sides.

    A finite check only. This expands the rows and quantifiers.
    """
    if not all(rows):
        return True
    if max(r.bit_count() for r in rows) <= 2:
        return two_witness(rows)
    assert len(rows) >= 1

    def ends(smaller):
        # Reduce the first and last rows to one choice.
        for a in range(smaller[0].bit_length()):
            if not smaller[0] & 1 << a:
                continue
            for b in range(smaller[-1].bit_length()):
                if smaller[-1] & 1 << b:
                    yield (1 << a, *smaller[1:-1], 1 << b)

    for i in range(len(rows) - 1):
        suffix = rows[i:]
        for opposite in (False, True):
            trimmed = [r ^ extreme(r, opposite) for r in suffix]
            trimmed[0] = suffix[0]
            trimmed[-1] = suffix[-1]
            if any(not fail(shorter) for shorter in ends(trimmed)):
                break
            bad = False
            for u in range(1, len(suffix) - 1):
                for v in range(u, len(suffix) - 1):
                    if u == v and suffix[u].bit_count() > 1:
                        continue
                    prefix = trimmed[:v+1]
                    prefix[u] = extreme(suffix[u], not opposite)
                    prefix[v] = extreme(suffix[v], opposite)
                    if any(not fail(shorter) for shorter in ends(prefix)):
                        bad = True
                        break
                if bad:
                    break
            if bad:
                break
        else:
            return True
    return False


def audit_reductions():
    count = yes = expanded = records = 0
    for n in range(1, 4):
        for table in range(1 << (1 << n)):
            f = Formula("E" * n, table_clauses(n, table))
            w, j, data = width_four(f)
            assert all(j % d == 0 for _, _, d in data)
            rows = explicit(w, j, data)
            assert rows is not None and all(rows)
            assert sum(r.bit_count() for r in rows) <= 2 * (j - 1)
            assert bool(propagate(rows)) != truth(f), f
            assert two_witness(tuple(rows)) == truth(f)
            count += 1
            yes += truth(f)
            expanded += j
            records += len(data)
    print("width four: formulas, feasible, layers, records", count, yes,
          expanded, records)


def audit_two_primes():
    rng = Random(412839)
    checks = feasible = 0

    assert width_four_prime_test(30, [])
    for d in (2, 3, 5, 6, 10, 15):
        assert width_four_prime_test(30, [(0, 0, d)])
    for d in (1, 4, 8, 9, 12, 25, 27, 30):
        try:
            width_four_prime_test(60*d, [(0, 0, d)])
        except ValueError:
            pass
        else:
            raise AssertionError(("malformed period accepted", d))
    print("single-period validation: six allowed, eight malformed, empty list")

    def run(data):
        nonlocal checks, feasible
        rows = explicit(4, 30, data)
        assert rows is not None
        for size, repeats in [(30, 1), (60, 2), (30 * (2**257 + 9), 3)]:
            # A C, if present, appears at least once per 30-layer period.
            # Three periods therefore include every kind of gap at a seam.
            target = not propagate(rows * repeats)
            assert width_four_prime_test(size, data) == target, (size, data)
            checks += 1
            feasible += target

    # The final B-only row meets an A-only row only across a period seam.
    seam = [(0, 0, 10), (1, 5, 10), (1, 1, 5), (1, 2, 5),
            (1, 3, 5), (1, 4, 10), (2, 9, 10)]
    assert not width_four_prime_test(10, seam)
    assert width_four_prime_test(20, seam)
    run(seam)
    for iteration in range(900):
        data = []
        for h in range(5):
            if rng.randrange(5) == 0:
                # Opposite sides can use independent primes in a phase.
                for x, p in ((0, 2), (2, 3)):
                    for v in range(p):
                        if rng.randrange(4) != 0:
                            data.append((x, h + 5*v, 5*p))
            else:
                p = rng.choice((1, 2, 3))
                options = [(0,), (2,), (0, 2)]
                if iteration % 9:
                    options.append((1,))
                for v in range(p):
                    data.extend((x, h + 5*v, 5*p) for x in rng.choice(options))
        run(data)
    print("width four, two primes: tests, feasible", checks, feasible)
    count = yes = expanded = records = 0
    for n in range(1, 4):
        for table in range(1 << (1 << n)):
            clauses = table_clauses(n, table)
            if len(clauses) > 2 or (n == 3 and len(clauses) == 2 and table % 3):
                continue
            f = Formula("E" * n, clauses)
            w, j, data = width_five(f)
            assert all(j % d == 0 for _, _, d in data)
            rows = explicit(w, j, data)
            assert rows is not None and all(rows)
            assert sum(r.bit_count() for r in rows) <= 2 * (j - 1)
            assert bool(propagate(rows)) != truth(f), f
            count += 1
            yes += truth(f)
            expanded += j
            records += len(data)
    print("width five, two primes: formulas, feasible, layers, records",
          count, yes, expanded, records)


def audit_six_layers():
    """All nonempty six-layer words, including merges to shorter periods."""
    tested = feasible = 0
    for rows in product((1, 2, 4, 5), repeat=6):
        work = list(rows)
        data = []
        for d in (1, 2, 3, 6):
            for h in range(d):
                for x in (0, 1, 2):
                    if all(work[i] & (1 << x) for i in range(h, 6, d)):
                        data.append((x, h, d))
                        for i in range(h, 6, d):
                            work[i] ^= 1 << x
        assert not any(work)
        assert explicit(4, 6, data) == list(rows)
        for repeats in (1, 2):
            actual = width_four_two_factors(6*repeats, data)
            assert actual == (not propagate(rows * repeats)), (rows, repeats)
            tested += 1
            feasible += actual
    print("all six-layer words and doubled words: inputs, feasible", tested, feasible)


def audit_binary_factors():
    """Common, unrelated and repeated prime factors, compared with full rows."""
    from math import gcd, lcm
    rng = Random(439321)
    count = feasible = no_common = repeated = 0

    def trial(data):
        nonlocal count, feasible, no_common, repeated
        periods = [d for x, r, d in data]
        length = lcm(*periods)
        for J in (length, 2 * length):
            rows = explicit(4, J, data)
            assert rows is not None and all(rows)
            result = width_four_two_factors(J, data)
            assert result == (not propagate(rows)), (J, data)
            count += 1
            feasible += result
            no_common += gcd(*periods) == 1
            repeated += any(d in (4, 9, 25) for d in periods)

    # Fix C in one phase. For the other phases divisible by p the list
    # is fixed, while the remaining layers may depend on a third prime.
    for p, q, r in ((2, 3, 5), (3, 5, 2), (2, 2, 3), (3, 3, 5)):
        for _ in range(36):
            phase = rng.randrange(p*q)
            data = [(1, phase, p*q)]
            for h in range(p*q):
                if h != phase and h % p == phase % p:
                    data.extend((x, h, p*q) for x in rng.choice(((0,), (2,), (0, 2))))
            for h in range(p*r):
                if h % p != phase % p:
                    data.extend((x, h, p*r) for x in rng.choice(((0,), (2,), (0, 2))))
            trial(data)
    for p, q in ((2, 3), (3, 5), (2, 5)):
        # The periods p, q, pq have gcd one. Some cases have just one
        # conflict-free stretch at the edge of the board.
        for u in range(p):
            for v in range(q):
                phase = next(j for j in range(p*q) if j%p == u and j%q == v)
                data = [(1, phase, p*q)]
                data.extend((0, i, p) for i in range(p) if i != u)
                data.extend((2, i, q) for i in range(q) if i != v)
                trial(data)
    # A huge additional record is optional beside the right start. No
    # iteration over its residual modulus or the board should be needed.
    huge = 2**127 - 1
    for data, expected in (([(1, 0, 3), (0, 1, 3), (2, 2, 3)], True),
                           ([(1, 0, 3), (2, 1, 3), (2, 2, 3)], False)):
        assert width_four_two_factors(3*huge, data + [(0, 2, 3*huge)]) == expected
    assert width_four_two_factors(huge, [(1, 0, huge)])
    print("binary factors: nonempty, feasible, gcd one, repeated prime",
          count, feasible, no_common, repeated)
    print("binary factors: three large-period checks")


def audit_witnesses():
    count = yes = thin = 0

    def check(sample):
        nonlocal count, yes, thin
        result = fail(sample)
        assert result == (propagate(sample) == 0), sample
        yes += result
        count += 1
        thin += max(m.bit_count() for m in sample) <= 2

    for width in range(2, 8):
        masks = tuple(m for m in range(1 << (width - 1)) if not (m & (m << 1)))
        for height in range(1, 5 if width <= 6 else 4):
            for sample in product(masks, repeat=height):
                check(sample)
    print("failure witnesses, exhaustive: boards, no path, at most two slots",
          count, yes, thin)
    count = yes = thin = 0
    rng = Random(314271)
    for width in range(5, 11):
        masks = tuple(m for m in range(1, 1 << (width - 1)) if not (m & (m << 1)))
        for _ in range(300):
            check(tuple(rng.choice(masks) for _ in range(rng.randint(4, 10))))
    print("failure witnesses, random: boards, no path, at most two slots",
          count, yes, thin)


if __name__ == "__main__":
    audit_reductions()
    audit_two_primes()
    audit_six_layers()
    audit_binary_factors()
    audit_witnesses()
    print("All checks passed.")
