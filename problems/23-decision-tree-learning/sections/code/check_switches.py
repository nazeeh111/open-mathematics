"""Direct enumeration of hidden switches, independent of the splice method."""

from fractions import Fraction
from functools import cache
from itertools import product
from groups import bits, cube, masks, switch_list, after_pins, tiny


@cache
def increasing(n):
    if n == 0:
        return ((0,), (1,))
    return tuple(a+b for a in increasing(n-1) for b in increasing(n-1)
                 if all(i <= j for i, j in zip(a, b)))


def private(f, free, b):
    for u in cube(free):
        if not u or u.bit_count() > b:
            continue
        cols = [tuple(f(x | y) for x in cube(u)) for y in cube(free ^ u)]
        live = [c for c in cols if c[0] != c[-1]]
        if not live or len(set(live)) != 1:
            continue
        c = live[0]
        if all(any(c[x] != c[x ^ i] for x in range(len(c)))
               for i in bits(len(c)-1)):
            yield u, Fraction(len(live), len(cols))


def audit(n):
    full = (1 << n) - 1
    tables = increasing(n)
    required = returned = extremal = 0
    for row in tables:
        got = switch_list(full, row.__getitem__, n, n, n)
        want = dict(private(row.__getitem__, full, n))
        assert set(want) <= got, (row, want, got)
        required += len(want)
        returned += len(got)
        extremal += sum(p == tiny(n - u.bit_count()) for u, p in want.items())
    print(n, "bits", len(tables), "tables", required, "required",
          returned, "listed", extremal, "at minimum activity", flush=True)


def hidden_pins():
    # Two raw triples and a shared bit. Test every possible hidden pinning.
    def f(x):
        h = x & 64
        return int(((x & 7).bit_count() >= 2 or (h and x & 1)) and
                   ((x & 56).bit_count() >= 2 or (h and bool(x & 8))))
    @cache
    def local(high, free, t):
        return switch_list(free, lambda x: f(x | high), 4, t, 7)

    full = 127
    assert {f(x) for x in cube(full)} == {0, 1}
    assert local(0, full, 5) == frozenset(bits(full))
    assert sum(p for _, _, p in masks(full, 7, 4, 3, 5)) == 1
    trials = need = 0
    for t, ell in product((0, 1, 2, 4), range(4)):
        got = after_pins(full, local, 4, ell, t, 7)
        for p in cube(full):
            if p.bit_count() <= ell:
                for val in cube(p):
                    for group, gamma in private(lambda x: f(x | val), full ^ p, 4):
                        if gamma >= tiny(t):
                            assert group in got
                            need += 1
                    trials += 1
    print("hidden pins", trials, "requirements", need, "covered", flush=True)
    assert 71 in local(56, 71, 0)
    assert 120 in local(7, 120, 0)


if __name__ == "__main__":
    assert __debug__
    hidden_pins()
    for n in range(1, 6):
        audit(n)
