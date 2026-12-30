"""Cross-check masks and diagonal sites. The single argument is the
pallet-loading project directory, containing one_vacancy.py.
"""
from functools import cache
from itertools import product
from math import gcd
from pathlib import Path
import json
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

if len(sys.argv) != 2:
    raise RuntimeError("supply the directory containing one_vacancy.py")
sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
from one_vacancy import find_hole, one_vacancy_grids


@cache
def all_holes(W, H, a, b):
    """Return all unit cells that can be left out by an ordinary tiling."""
    if W*H == 0 or (W*H-1) % (a*b):
        return frozenset()
    full = (1 << (W*H)) - 1
    choices = [[] for _ in range(W*H)]
    for w, h in {(a, b), (b, a)}:
        shape = sum(1 << (x + W*y) for x in range(w) for y in range(h))
        for x, y in product(range(W-w+1), range(H-h+1)):
            i = x + W*y
            choices[i].append(shape << i)

    @cache
    def exact(remaining):
        if not remaining:
            return True
        i = (remaining & -remaining).bit_length() - 1
        return any(mask & remaining == mask and exact(remaining ^ mask)
                   for mask in choices[i])

    return frozenset((i % W, i // W) for i in range(W*H) if exact(full ^ (1 << i)))


def validate_grid(W, H, a, b, x, y, grids):
    assert len(grids) <= 8
    area = 0
    for i, (s, t, w, h, u, v) in enumerate(grids):
        assert {u, v} == {a, b}
        assert 0 <= s < s+w <= W and 0 <= t < t+h <= H
        assert w % u == h % v == 0
        assert x < s or x >= s+w or y < t or y >= t+h
        area += w*h
        for p, q, r, z, _, _ in grids[:i]:
            assert s+w <= p or p+r <= s or t+h <= q or q+z <= t
    assert area == W*H-1


def send(W, H, a, b, n, x, y, fixed, site, single):
    data = [W, H, a, b, n, x, y, int(fixed), 0 if site is None else site+1, int(single)]
    print(json.dumps(data, separators=(",", ":")))


def expected_site(W, H, a, b, feasible):
    if min(a, b) == 1:
        if (0, 0) in feasible:
            return 0
        last = max(a, b)-1
        return last if (last, last) in feasible else None
    if gcd(a, b) != 1:
        return None
    ans = find_hole(W, H, a, b)
    if ans is None:
        return None
    assert ans[0] == ans[1] and ans in feasible
    return ans[0]


def exhaustive():
    for W, H, a, b in product(range(1, 10), range(1, 10), range(1, 5), range(1, 5)):
        feasible = all_holes(W, H, a, b)
        site = expected_site(W, H, a, b, feasible)
        if W*H > 1:
            assert (site is not None) == bool(feasible), (W, H, a, b, feasible, site)
        g = gcd(a, b)
        w, h, u, v = W//g, H//g, a//g, b//g
        n = max(1, (w*h-1)//(u*v))
        single = w*h == n*u*v+1 and bool(all_holes(w, h, u, v))
        for x, y in product(range(W), range(H)):
            fixed = (x, y) in feasible
            if min(a, b) > 1 and g == 1:
                arrays = one_vacancy_grids(W, H, a, b, x, y)
                assert (arrays is not None) == fixed
                if fixed:
                    validate_grid(W, H, a, b, x, y, arrays)
            send(W, H, a, b, n, x, y, fixed, site, single)


def families():
    for a, b in [(3, 4), (3, 5), (11, 7), (34, 55), (2**256, 2**256+1),
                 (2**1000+1, 2**1000), (2**2050+3, 2**2050+4)]:
        p = a*b
        for i, j in product((0, a-1), (0, b-1)):
            t = i + a*((j-i)*pow(a, -1, b) % b)
            if t == 0:
                t = p
            W, H = 2*t+1+p, 2*t+1+3*p
            n, rest = divmod(W*H-1, p)
            assert rest == 0
            z, same = find_hole(W, H, a, b)
            assert z == same
            grids = one_vacancy_grids(W, H, a, b, t+p, t)
            validate_grid(W, H, a, b, t+p, t, grids)
            send(W, H, a, b, n, t+p, t, True, z, True)
            send(W, H, a, b, n+1, 0, t, False, z, False)
            send(91*H+90, 91*W+40, b*91, a*91, n, 1, 1, False, None, True)
        if min(a, b) >= 3:
            send(p+1, p+1, a, b, p+2, 0, 0, False, None, False)
    for k in (7, 2**109, 2**2099):
        send(1, k*13+1, 1, k, 13, 0, 0, True, 0, True)
        send(k*13+1, 1, k, 1, 13, k, 0, True, 0, True)
        send(2*k-1, 2*k-1, 1, k, 4*k-4, k-1, k-1, True, k-1, True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    exhaustive()
    families()
