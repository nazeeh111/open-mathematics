#!/usr/bin/env python3
"""Exact arithmetic for nested windows on sixteen couples.

Run with python3 -I window-assemble.py PATH, with PATH as specified in
windows-verify.md. The previous full-cut verifier supplies its file manifest,
copy routine, upper bounds on residual variables and table reader.
"""
import json
import runpy
import sys
from collections import defaultdict
from fractions import Fraction as F
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
gates = runpy.run_path(str(here/"gates-assemble.py"))
S = gates["SCALE"]
assert S == 10**17
Z = [748, 748, 748, 795, 845, 944]


def tables():
    rows = iter((here/"window-cost.txt").read_text().splitlines())
    result = {}
    for tag in ("general", "swaps"):
        h = [0, 28, 44]
        for n in range(3, 10):
            kind, count, name, cost, typ, *data = next(rows).split()
            assert (kind, count, name, typ) == (tag, str(n), "bound", "prefixes")
            assert len(data) == n+1 and data[0] == "1" and data[n] == "0"
            h.append(int(cost))
        result[tag] = [h[max(0, d-6)] for d in range(16)]
    assert next(rows, None) is None
    return result


def extreme(values, m, choose):
    # Total length 2m on sixteen lines. Index by the number of holes.
    n = 240-2*m
    result = [0]+[None]*n
    for _ in range(16):
        result = [choose(result[j-b]+values[15-b] for b in range(min(15, j)+1)
                         if result[j-b] is not None)
                  for j in range(n+1)]
    return result[n]


def reduced(row):
    return {k: v for k, v in row.items() if v}


def old(d):
    a, b = divmod(max(0, d-6), 2)
    return 44*a+b*(28 if a < 2 else 24)


def compute(root, index, H):
    import model
    from check import W, histogram, dot, term
    from counts import reserve
    from reserve import overshoot

    rows = model.model(index)
    prices = {}
    total = defaultdict(F)
    total[0, 0, 0] = F(S, 48)
    for name, price in json.loads((root/f"q{index}.json").read_text()):
        key = tuple(name)
        assert key not in prices and type(price) is int
        assert price >= 0 or key[0] == "eq"
        prices[key] = price
        for v, c in rows[key].items():
            assert isinstance(c, (F, int))
            total[v] += F(c)*price
    fixed, rate = total.pop(()), total.pop((0,))
    residual = sum((gates["cap"](v)*c for v, c in total.items() if c > 0), F())
    print("q", index, "prices", len(prices), "fixed", fixed, "rate", rate, "error", residual)
    # Reconstruct the complete row before using the new inequality.
    h = histogram()
    assert len(h) == 16
    assert h[0] == 16*W()-W(0)+W(1)
    for d in range(1, 16):
        assert reduced(h[d]) == reduced(W(d-1)-2*W(d)+W(d+1))
    key = ("clip", 6, 6, 1)
    form = dot(h, old)-F(1, 2)*W(6, 0)
    for i in range(16):
        form -= (16-i)*term("u", 6, i)
    assert reduced(rows[key]) == reduced(form)
    clip = prices[key]
    line = [prices.get(("h", d), 0) for d in range(16)]
    for d in range(16):
        assert h[d] == rows["h", d]
    print("clip", clip, "degrees", *line)
    # Check precisely the m-dependent rows.
    penalty = F()
    for key, amount in prices.items():
        if key[0] not in ("long", "pen"):
            continue
        which, b = key
        loss = F(64, 3) if which == "pen" else F(26*(12-b))
        label = "pen" if which == "pen" else "a"
        coeff = {(): loss*(120-index)}
        coeff.update({(label, b, i): -1 for i in range(comb(14-b, 2)+1)})
        assert reduced(rows[key]) == reduced(coeff)
        penalty += amount*loss
    if index == 117:
        assert [k for k in prices if k[0] == "t"] == [("t", 6, 0)]
        assert overshoot(16, 8, 17) == 461 and 2*reserve(16, 8, 6, 17) == 748
        assert rows["t", 6, 0] == F(1, 2)*(W(6, 0)-W(0, 0))+42*W(0)-748*W()
    if index == 119:
        assert penalty == 4607788977924151096
    print("correction rate", penalty)
    for m in range(115 if index == 117 else index, index+1):
        for tag in (("general", "swaps") if m == 119 else
                    ("swaps",) if m == 120 else ("general",)):
            values = H[tag]
            costs = [line[d]+clip*(old(d)-values[d]) for d in range(16)]
            assert min(costs) >= 0
            payment = extreme(costs, m, min)
            size = extreme(values, m, max)
            extra = penalty*(120-m) if tag == "swaps" else F()
            budget = fixed+2*m*rate+residual+(index-m)*penalty
            U = (size+84*m-Z[m-115])//4
            V = (budget-payment-extra)//S
            print(m, tag, "size", size, "payment", payment, "extra", extra,
                  "numerator", budget-payment-extra, "pairs", U, "triples", V, flush=True)
            yield (m, tag), (U, V)


def verify(base):
    root = base/"code"/"sixteen"
    sys.path.insert(0, str(root/"triples"))
    H = tables()
    direct = dict(x for m in range(117, 121) for x in compute(root/"triples", m, H))
    import cross
    import paircap
    u = [paircap.bound(8, m) for m in range(115)]
    v = [cross.bound(8, m) for m in range(115)]
    assert max(u) <= 2943 and max(v) <= 28454
    data = (base/"code"/"eightcuts"/"w21.txt").read_text().splitlines()[0].split()
    A, B, L = map(int, data[3:6])
    assert (A, B, L) == (127102368, 10**7, 244971557)
    table = gates["table"]()

    def combine(m, x, y, z):
        return 1+m+x+y+(A*y+L*z)//B

    print("through 114", max(u), max(v), 1547, combine(114, max(u), max(v), 1547))
    for (m, tag), (x, y) in direct.items():
        z = {115: 1547, 116: 1588, 117: 1588, 118: 1588,
             119: 1613 if tag == "swaps" else 1583, 120: 1638}[m]
        print(m, tag, x, y, z, combine(m, x, y, z))
    # Independently apply the full-cut bounds to each choice of parameters.
    best = (0,)
    for m in range(121):
        for z in range(-1, (m-8)//2+1) if m >= 8 else (-1,):
            for big in (False, True):
                if big and (z <= 0 or m < 9+2*z):
                    continue
                f = 0 if z == -1 else max(table[z][int(big):])
                if z >= 54 and not big and m-8-2*z <= 3:
                    val = 195472+(2**(m-8-2*z)-1)*14432
                    best = max(best, (val, m, z, big))
                    continue
                force = m == 120 or (big and 9+2*z == m == 119)
                x, y = direct[m, "swaps" if force else "general"] if m >= 115 else (u[m], v[m])
                val = combine(m, x, y, f)
                best = max(best, (val, m, z, big, x, y, f))
    print("maximum", *best)
    assert best == (434560, 119, 54, True, 3041, 28637, 1583)


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        dest = Path(directory)
        gates["copy"](dest)
        verify(dest)
