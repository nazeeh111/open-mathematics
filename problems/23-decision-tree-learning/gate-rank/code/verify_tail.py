"""Large end-to-end oracle learning with exact error counts for the rare leaves."""
from fractions import Fraction
from json import dumps
from learner import learn
from trees import demand, leaves, summary


def check(n, blocks, size, want):
    # Each integer is the support of one conjunction on a disjoint block.
    full = (1 << n)-1
    used = 0
    for m in blocks:
        demand(m > 0 and m & used == 0 and m <= full, 'disjoint blocks')
        used |= m
    calls = 0
    def ask(x):
        nonlocal calls
        calls += 1
        demand(0 <= x <= full, 'query range')
        return int(any(x & m == m for m in blocks))
    stats = {}
    tree = learn(n, size, Fraction(1, 4), ask, stats=stats)
    length, depth = summary(tree)
    total = errors = short_errors = 0
    for mask, ones, label in leaves(tree):
        free = full ^ mask
        ways = 1 << free.bit_count()
        reject = 1 << (free & ~used).bit_count()
        for m in blocks:
            # Exactly one completion makes this term true unless a zero
            # already killed it. Multiply since the blocks are disjoint.
            reject *= (1 << (m & free).bit_count()) - int((m & mask) == (m & ones))
        err = reject if label else ways-reject
        errors += err
        short_errors += err if mask.bit_count() < depth else 0
        total += ways
    demand(total == 1 << n and errors == want and short_errors == 0 and 4*errors <= total,
           f'unexpected tail {depth=} {length=} {errors=} {short_errors=} {want=}')
    print(dumps(dict(case='disjoint', n=n, lengths=[m.bit_count() for m in blocks],
                     size=size, stats=stats, calls=calls, leaves=length, depth=depth,
                     wrong_assignments=errors), sort_keys=True), flush=True)


if __name__ == '__main__':
    N = 260
    ALL = (1 << N)-1
    check(N, (ALL,), N+1, 1)
    # Short block first. A zero on the first probe covers two short
    # assignments and a zero on the second one more.
    check(N, (3, ALL ^ 3), 2*(N-1)+1, 3)
    # Reverse the two block lengths. On the still-live long prefix
    # at the cutoff there are 2**42 completions with both short bits 1,
    # and three further completions with the long block all ones.
    # Near the cap also account for the last failed long probes.
    hi = 3 << (N-2)
    check(N, (ALL ^ hi, hi), 2*(N-1)+1, (1 << 44)+3)
