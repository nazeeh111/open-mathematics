"""Exhaustive and symbolic checks of the core and rows in the paper."""
import json
from groups import bits, union, recognize, Obstruction, learn, predict
from check_groups import exact_class, smallest


def grid(t, m):
    """A full core or row, and at least one high bit in every ordinary row."""
    assert t >= 2 and m >= 1
    core = (1 << t) - 1
    rows = tuple(core << (t*i) for i in range(1, m + 1))
    free = union((core, *rows))

    def oracle(word):
        return (all(word & row for row in rows) and
                any(word & row == row for row in (core, *rows)))

    return oracle, free, core, rows


def rectangle(r, t):
    m = r + 1 - t
    f, full, core, rows = grid(t, m)
    n = full.bit_count()
    assert n == ((r + 2) ** 2) // 4
    p = core | union(y & -y for y in rows)
    assert p.bit_count() == r + 1
    assert f(p) and all(not f(p ^ i) for i in bits(p))
    for i in bits(core):
        holes = i | (p & ~core)
        assert not f(full ^ holes)
        assert all(f((full ^ holes) | j) for j in bits(holes))
    assert not exact_class(f, full, 0, r)
    assert exact_class(f, full, 0, r + 1)
    for i in bits(full):
        for h in (0, i):
            assert exact_class(f, full ^ i, h, r)
    return dict(r=r, columns=t, rows=m, positions=n, single_pins=2*n, words=1 << n)


def test_nonmember(r, t):
    f, full, _, _ = grid(t, r + 1 - t)
    try:
        recognize(f, full, r, 1 << full.bit_count())
    except Obstruction as ob:
        assert ob.free == full and not ob.high
        return [r, t, ob.free.bit_count(), ob.cause]
    raise AssertionError("Missing the minimal obstruction")


def path(m):
    """The short alternating decision list, packed in consecutive pairs."""
    def f(word):
        for i in range(m):
            if word & (1 << (2*i)):
                return True
            if not word & (2 << (2*i)):
                return False
        return True
    return f


def lists():
    checks = 0
    for m in range(1, 5):
        n, f = 2*m, path(m)
        for r in range(1, m+1):
            budget = m - r
            assert smallest(f, (1 << n) - 1, r) == budget
            if budget:
                assert learn(n, r, 2*m+1, budget-1, 1/4, f) is None
            tree = learn(n, r, 2*m+1, budget, 1/4, f)
            assert tree is not None
            errors = 0
            for x in range(1 << n):
                y = predict(tree, x)
                assert not y or f(x)
                errors += y != f(x)
            assert 4 * errors <= 1 << n
            checks += 1
    return checks


def main():
    # The three-position r=1 restriction.
    f = lambda x: bool((x & 1) or (x & 6) == 6)
    assert not exact_class(f, 7, 0, 1)
    assert all(exact_class(f, 7 ^ i, h, 1) for i in bits(7) for h in (0, i))
    rows = [rectangle(r, t) for r in range(2, 7)
            for t in sorted({(r+2)//2, (r+3)//2})]
    return {
        "rectangles": rows,
        "all_pins": 6 + sum(y["single_pins"] for y in rows),
        "algorithm": [test_nonmember(y["r"], y["columns"])
                      for y in rows if y["r"] <= 4],
        "decision_lists": lists(),
    }


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
