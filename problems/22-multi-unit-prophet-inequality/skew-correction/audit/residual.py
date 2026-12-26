"""Match the finite Lean reduction to the two archived cost calculations.

This is a repository-level check of parameter coverage and scalar signs.
Run the local cost proofs with uniform-lower-bound/anc/replay.sh separately.
"""

import sys
from collections import Counter, defaultdict
from pathlib import Path
from runpy import run_path

UNIT = 1 << 46


def bits(a, b):
    # Capacity k corresponds to bit k.
    if b < a:
        return 0
    assert a >= 0
    return (1 << (b + 1)) - (1 << a)


def residual(index):
    # Intersect the defining inequalities of Skew.remaining, one row per M.
    stop = defaultdict(int)
    for a, b, h in index:
        stop[h] |= bits(a, b)
    retired = 0
    rows = {}
    for m in range(1, 125000):
        retired |= stop[m]
        if m < 18:
            continue
        top = min(44 * m - 1, 8 * m - 1 + (640 if m < 57 else 0))
        if m > 625:
            top = min(top, (625 * m - 1) // (m - 625))
        active = bits(5, top) & ~retired
        if active:
            rows[m] = active
    assert sum(row.bit_count() for row in rows.values()) == 12743538
    assert max(rows) == 23602
    assert max(row.bit_length() - 1 for row in rows.values()) == 5623
    assert max(m + row.bit_length() - 1 for m, row in rows.items()) == 24244
    return rows


def rectangle(k, m, base, cost):
    # Compare after isolating D and squaring the nonnegative sides.
    scale = k * m * (k + m)
    a = base * scale - 1500 * m**2 - 10000 * k * m - 10300 * k**2
    b = 11750 * k * m**2
    assert a > 0 and cost >= 0
    left = max(0, 100000 * scale * cost - UNIT * b)
    assert left * left * (k + m) <= (a * UNIT) ** 2 * k * m


def domain(mode, l, u, a, b, m):
    if mode == "S":
        assert 5 <= l <= u <= 720 and a in (3001, 6001) and b == 0
        return bits(l, u) if m >= a else 0
    assert mode == "D" and 24 <= l < u <= 90 and 0 <= a < b <= 1000
    if m < 3001 or m <= l * l:
        return 0
    # D^2=km/(k+m), rate=k/(k+m). Work with closed endpoints.
    left = max(-(-l * l * m // (m - l * l)), -(-a * m // (1000 - a)), 721)
    right = 5623
    if m > u * u:
        right = min(right, u * u * m // (m - u * u))
    if b < 1000:
        right = min(right, b * m // (1000 - b))
    return bits(left, right)


def remove(rows, m, mask):
    hit = rows.get(m, 0) & mask
    if hit:
        rows[m] ^= hit
    return hit.bit_count()


def partition(rows, plan, results, regions, values, omit=None):
    # The first applicable certificate in each family takes ownership.
    rows = rows.copy()
    pairs = Counter()
    used = Counter()
    assert len(plan) == len(results) == 21118 and len(regions) == len(values) == 58
    for i, (p, data) in enumerate(zip(plan, results), 1):
        k, l, m, h = map(int, p[:4])
        assert 5 <= k <= l and 13 <= m <= h <= 6000
        j, c, z, fee = map(int, data)
        assert i == j and 0 <= z and 0 <= fee and z + fee < c
        rectangle(k, m, 15250, c)
        rectangle(k, m, 15015, z + fee)
        mask = bits(k, min(l, 5623))
        hits = 0
        if omit != ("rectangle", i):
            for t in range(max(18, m), h + 1):
                allowed = 5623 if t <= 3000 else 15
                hits += remove(rows, t, mask & bits(5, allowed))
        if hits:
            pairs["rectangle"] += hits
            used["rectangle"] += 1
    for i, (p, data) in enumerate(zip(regions, values), 1):
        assert len(data) == 12 and data[:6] == [str(i)] + p[:5]
        loss, v, correction, fee, index, gap = map(int, data[6:])
        assert min(v, correction, fee) >= 0 and 1 <= index <= int(p[8])
        assert gap == loss - 1024 * (v + correction + fee) and 20000 * gap >= 47 * UNIT
        mode = p[0]
        l, u, a, b = map(int, p[1:5])
        if omit == (mode, i):
            continue
        hits = 0
        for m, remaining in rows.items():
            if remaining:
                hits += remove(rows, m, domain(mode, l, u, a, b, m))
        if hits:
            pairs[mode] += hits
            used[mode] += 1
    missing = [(m, row) for m, row in rows.items() if row]
    if missing:
        m, row = missing[0]
        k = (row & -row).bit_length() - 1
        raise ValueError(f"uncovered k={k}, T={k + m - 1}, M={m}")
    assert sum(pairs.values()) == 12743538
    return pairs, used


def read(path):
    return [x.split() for x in path.read_text(encoding="ascii").splitlines()]


def main(root, skew):
    counts = run_path(str(skew / "anc/count.py"))
    index = counts["read"](skew / "anc/bounds.txt")
    counts["match"](index, root / "monotonicity/lean/Prophet58")
    rows = residual(index)
    q = root / "uniform-lower-bound"
    anc = q / "anc"
    out = q / "verified"
    plan, regions = read(anc / "rectangles.txt"), read(anc / "bands.txt")
    primary = read(out / "rows.txt"), read(out / "regions.txt")
    other = read(out / "second-rows.txt"), read(out / "second-regions.txt")
    # Reuse the alternate check of the lower bounds on the allowance.
    verify = run_path(str(anc / "alternate/independent.py"))
    both = []
    for label, (records, values) in zip(("first", "second"), (primary, other)):
        for p, data in zip(regions, values):
            verify["spline_loss"](int(data[6]), p[0], *map(int, p[1:5]))
        count, used = partition(rows, plan, records, regions, values)
        both.append((count, used))
        print(label, "pairs and contributing rows by family")
        for mode in ("rectangle", "S", "D"):
            print(mode, count[mode], used[mode])
    assert both[0] == both[1]
    assert both[0][0] == {"rectangle": 4778733, "S": 7916298, "D": 48507}
    assert both[0][1] == {"rectangle": 18347, "S": 28, "D": 1}
    print("All 12743538 pairs accounted for in each assembly")
    tests = [
        ("rectangle", 55, plan, ["5", "5", "18", "18"], "k=5, T=22, M=18"),
        ("S", 12, regions, ["S", "16", "16", "3001", "0"], "k=16, T=3016, M=3001"),
        ("D", 41, regions, ["D", "24", "27", "125", "250"], "k=721, T=3721, M=3001"),
    ]
    for mode, i, table, params, witness in tests:
        assert table[i - 1][: len(params)] == params
        try:
            partition(rows, plan, primary[0], regions, primary[1], (mode, i))
        except ValueError as e:
            assert str(e) == "uncovered " + witness
            print("Rejected omission", mode, i, str(e))
        else:
            raise RuntimeError(f"unexpected alternate coverage for {i}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    skew = Path(__file__).resolve().parents[1]
    if len(sys.argv) != 1:
        raise SystemExit("Run in the repository without arguments")
    main(skew.parent, skew)
