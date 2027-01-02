"""Audit the masked splice procedure against every Cartesian cut, up to four bits."""
from collections import Counter
from groups import cube, product_blocks, splice_factors, unions


def audit(n):
    full = (1 << n) - 1
    stats = Counter()
    for mask in range(1, 1 << (1 << n)):
        rows = tuple(x for x in cube(full) if mask >> x & 1)
        def present(x):
            return (mask >> x) & 1
        def fails(c, m):
            return any(not ((x ^ y) & ~(c | m)) and
                       not present((x & c) | (y & ~c))
                       for x in rows for y in rows)
        blocks = splice_factors(full, fails)
        obtained = set(unions(blocks, n))
        expected = {p for p in cube(full)
                    if len({x & p for x in rows}) * len({x & ~p for x in rows})
                    == len(rows)}
        assert obtained == expected
        wanted = tuple(p for p in blocks
                       if len({x & p for x in rows}) < 1 << p.bit_count())
        got = product_blocks(full, present, max(1, n))
        assert wanted == got
        for budget in range(n+1):
            available = unions(got, budget)
            assert len(available)*len(rows) <= 1 << (budget+n)
            assert sum(1 << u.bit_count() for u in available) * len(rows) <= 1 << (2*budget+n)
        stats["events"] += 1
        stats["cuts"] += len(expected)
        stats["merges"] += n - len(blocks)
        stats["price tests"] += n + 1
    return dict(stats)


def many_changes():
    # Equality on three bits has no two satisfying words differing just
    # inside C and a single other position.
    full = 7
    answers = (0, 7)
    def fails(c, m):
        return any(not ((x ^ y) & ~(c | m)) and
                   ((x & c) | (y & ~c)) not in answers
                   for x in answers for y in answers)
    assert not fails(1, 2) and not fails(1, 4) and fails(1, 6)
    assert splice_factors(full, fails) == (7,)
    print("two simultaneous exterior changes are necessary")


if __name__ == "__main__":
    assert __debug__
    many_changes()
    for n in range(5):
        print("bits", n, audit(n), flush=True)
