#!/usr/bin/env python3
"""Exact certificate for directed window extensions. See extensions-verify.md.

The row generator and its dependencies are T. Atashbar's version 1.7.
Only hash-checked files are imported. No optimization or floating point.
"""
import json
import runpy
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
previous = runpy.run_path(str(here / "window-assemble.py"))
gates = previous["gates"]
scale = 10**17


def table():
    lines = iter((here / "extension-bounds.txt").read_text().splitlines())
    result = {}
    for s in (5, 6, 7):
        for R in range(56):
            a, b, *h = map(int, next(lines).split())
            assert (a, b) == (s, R) and len(h) == s + 1
            assert all(0 <= u <= (i+1)*comb(s, 2) for i, u in enumerate(h))
            result[s, R] = [0] + h
    assert next(lines, None) is None
    return result


def price_list():
    result = {}
    for identifier, value in json.loads((here / "extension-prices.json").read_text()):
        k = tuple(identifier)
        assert type(k[0]) is str and all(type(x) in (int, str) for x in k)
        assert k not in result and type(value) is int and value
        assert k[0] == "eq" or value > 0
        result[k] = value
    return result


def directed(b):
    n = 14-b
    c = comb(n-1, 2)
    for z in range(comb(n, 2)+1):
        for y in range(min(z, c, 2*c+1-z)+1):
            yield "flow", b, z, y


def coefficient(k, rows, H, seven, m, swaps):
    from check import term, W, histogram, dot, Form
    op, *args = k
    if op == "new":
        assert args == [6, 16]
        return (dot(histogram(), lambda d: seven[d]) - F(1, 2)*W(6, 0)
                - Form({("u", 6, z): 16-z for z in range(16)}))
    if op == "chain":
        b, z, r = args
        assert b == 3 and r in (2, 3, 4) and r < z <= 55
        return (Form({("h", b, z, i): H[9-r, z-i][i-r]
                      for i in range(r+1, min(10, z)+1)}) - term("w", b, z, r))
    if op == "ends":
        b, z = args
        assert 0 <= b <= 5 and 0 <= z <= comb(14-b, 2)
        return term("u", b, z) + histogram()[b+1] - term("ep", b, z)
    if op == "path":
        b, r = args
        assert 1 <= b <= 5 and r >= 1
        return Form({("ep", j, z): sign for j, sign in [(b-1, 1), (b, -1)]
                     for z in range(r, comb(14-j, 2)+1)})
    if op in ("drop", "stair"):
        b, *h = args
        assert 1 <= b <= 5
        size = comb(14-b, 2)+1
        if op == "drop":
            assert len(h) == 1
            h *= size
        assert len(h) == size and all(type(r) is int and r >= 0 for r in h)
        assert all(u >= v for u, v in zip(h, h[1:]))
        if op == "stair":
            return Form({f: sign for j, sign in [(b-1, 1), (b, -1)]
                         for f in directed(j) if f[2]-f[3] >= h[f[3]]})
        # Complement of a constant threshold. Each longer window has two parents.
        return (2*(W(b)-W(b+1))
                - Form({f: sign for j, sign in [(b-1, 1), (b, -1)]
                        for f in directed(j) if f[2]-f[3] < h[0]}))
    if swaps and op in ("pen", "long"):
        # In the swap-only model the two error budgets vanish.
        if m == 120 and op == "long":
            assert k not in rows
            return Form()
        return Form({v: a for v, a in rows[k].items() if v})
    return rows[k]


def deficits(n, parts=16, low=0):
    # Sorted deficits partition 240 - 2*m, at most four.
    if parts == 0:
        if n == 0:
            yield ()
        return
    for v in range(low, n//parts+1):
        for tail in deficits(n-v, parts-1, v):
            yield (v,) + tail


def certify(rows, prices, H, m, swaps):
    seven = previous["tables"]()["swaps" if swaps else "general"]
    total = defaultdict(F)
    total[0, 0, 0] = F(scale, 48)
    for k, value in prices.items():
        row = coefficient(k, rows, H, seven, m, swaps)
        for t, a in row.items():
            assert isinstance(a, (int, F))
            total[t] += value*a
    main = total.pop((), 0) + 2*m*total.pop((0,), 0)
    # Evaluate the residual one-window counts jointly on each side.
    rate = [total.pop((b,), 0) for b in range(1, 15)]
    words = list(deficits(240-2*m))
    pay = max(sum(c*max(15-v-b, 0) for b, c in enumerate(rate, 1) for v in w)
              for w in words)
    error = sum((gates["cap"](t)*c for t, c in total.items() if c > 0), F())
    limit = (main+pay+error)//scale
    print(m, "swaps" if swaps else "general", "main", main, "lengths", len(words), pay,
          "error", error, "numerator", 21*(main+pay+error),
          "triples", limit, flush=True)
    return limit


def verify(base):
    sys.path.insert(0, str(base / "code/sixteen/triples"))
    import model
    H = table()
    prices = price_list()
    print("scale", scale, "terms", len(prices))
    print("row counts", sorted(Counter(k[0] for k in prices).items()))
    # Retain the earlier estimate at m=117. See the reserve discussion.
    cert = {}
    for m in range(118, 121):
        rows = model.model(m)
        for swaps in ([False, True] if m == 119 else [m == 120]):
            cert[m, swaps] = certify(rows, prices, H, m, swaps)
    assert list(cert.values()) == [28521, 28548, 28452, 28415]
    w = (base / "code/eightcuts/w21.txt").read_text().splitlines()[0].split()
    A, B, L = map(int, w[3:6])
    assert (A, B, L) == (127102368, 10**7, 244971557)
    # Numerical inputs and case split from the nested-window theorem.
    cases = [(114, False, 2943, 1547), (115, False, 2944, 1547),
             (116, False, 2972, 1588), (117, False, 3003, 1588),
             (118, False, 3022, 1588), (119, False, 3041, 1583),
             (119, True, 3037, 1613), (120, True, 3044, 1638)]
    low = {114: 28454, 115: 27922, 116: 28188, 117: 28451}
    best = 195472 + 7*14432
    for m, swaps, pairs, full in cases:
        v = low[m] if m <= 117 else cert[m, swaps]
        cost = 1+m+pairs+v+(A*v+L*full)//B
        print(m, int(swaps), pairs, v, full, cost)
        best = max(best, cost)
    print("maximum bound", best)
    assert best == 433339


if __name__ == "__main__":
    with TemporaryDirectory() as name:
        base = Path(name)
        gates["copy"](base)
        verify(base)
