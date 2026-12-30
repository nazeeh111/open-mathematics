"""Finite checks for the trajectory and reconstruction results."""
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path

from census import classify
from decomposition import Layout, combine, observed, solve
from independent import check_table, direct_counts, fano
from observations import (ROOT, central_word, columns, digit_word, fifth, label,
                          levels, probes, read, run, step, transcript, visible)

HERE = Path(__file__).resolve().parent
CASES = {
    (3, 2): (1, 0),
    (3, 3): (3, 2),
    (4, 2): (1, 0),
    (4, 3): (5, 2),
    (5, 4): (79, 0),
    (5, 5): (747, 101),
    (6, 4): (175, 0),
}


def elementary():
    # Two comparisons exchange on exactly the same inputs.
    first = ((0, 1), (2, 3))
    cross = ((0, 2), (1, 3))
    network = (first, cross)
    bits = columns(4)
    watched = levels(bits)[2]
    cuts = transcript(bits, network, watched)
    assert cuts[1][0] ^ cuts[2][0] == cuts[1][1] ^ cuts[2][1] != 0
    assert visible(cuts) == network

    # A currently inactive edge can be needed after an earlier change.
    skeleton = (((2, 3),), ((0, 3), (1, 2)), ((2, 3),), ())
    layout = observed(4, (3,), skeleton)
    assert layout.forced == skeleton
    assert all(not ((run(x, skeleton) >> 1) & 1
                    and not (run(x, skeleton) >> 2) & 1) for x in range(16))
    answer = solve(layout)
    assert (0, 1) in answer[2] and (1, 2) in answer[3]
    assert layout.project(answer) == layout.cuts
    for x in range(16):
        assert run(x, answer) == label(4, 4 - x.bit_count())

    # The last pair is dormant on the original network, but is a
    # shared choice: retain it when assigned, even before it exchanges.
    base = (((3, 4),), ((0, 1), (2, 4)), (), ((0, 1),))
    changed = base[:2] + (((1, 4),), base[3])
    layout = observed(5, (2,), base)
    assert (0, 1) in layout.shared[3]
    assert layout.allowed(changed) and layout.project(changed) == layout.cuts
    assert all(run(x, base) == run(x, base[:-1]) for x in range(32))
    assert run(3, changed[:-1]) == 17 and run(3, changed) == 18
    # Exercise the combination routine with this shared decision pinned.
    # Append a sorting suffix so that every boundary test also finishes.
    suffix = read(5, ROOT / "networks" / "5.txt")
    layout = observed(5, (2,), base + suffix)
    assert layout.allowed(changed + suffix)
    fixed = list(layout.forced)
    fixed[2], fixed[3] = changed[2], changed[3]
    assert (1, 4) in layout.local[2, 5][2] and (0, 1) in layout.shared[3]
    assert not layout.forced[2] and not layout.forced[3]
    # Use the known suffix, without simplifying its dormant gates.
    fixed[4:] = suffix
    result = combine(layout, tuple(fixed), Counter())
    assert result and (0, 1) in result[3] and (1, 4) in result[2]
    assert run(3, result[:4]) == 18
    assert all(run(x, result) == label(5, 5 - x.bit_count()) for x in range(32))

    q = read(18, HERE / "two.txt")
    bits = columns(18)
    masks = levels(bits)
    state = transcript(bits, q, (1 << (1 << 18)) - 1)
    changes = state[-2][8] & ~state[-2][9]
    assert changes.bit_count() == 2
    assert [i for i, m in enumerate(masks) if m & changes] == [8, 10]
    for group in ((1, 2, 17, 18), (9, 10)):
        y = sum(1 << (i - 1) for i in group + tuple(range(11, 17)))
        assert changes >> y & 1 and run(y, q) != run(y, q[:-1])
    # Only the boundary data are fed to the layout constructor.
    assert (8, 9) in observed(18, (9,), q).shared[4]
    print("Equal change lists, later activations and the two exceptional words passed.")


def counts():
    assert probes() == (1104, 15876)
    check_table(HERE / "balanced.txt")
    assert [fifth(m) for m in (3, 5, 9)] == [10, 174, 18646]
    assert fano() == 28
    assert sum(comb(18, k) - 1 for k in range(2, 17)) == 262091
    assert 3**9 - 19 == 19664
    print("Both readers verified 1,104 probes and 15,876 requests.")
    print("The 28 seven-point rows, eight labelled partners and reflection pairs passed.")


def small(n, d):
    k = n // 2
    stats, histogram, answer = classify(n, d, k)
    a, b = stats.get("sorted level", 0), stats.get("extendible", 0)
    assert sum(histogram.values()) == a
    if answer is not None:
        assert b
        for x in range(1 << n):
            assert run(x, answer) == label(n, n - x.bit_count())
    else:
        assert not b
    p, q, size = direct_counts(n, d, k)
    assert CASES[n, d] == (a, b) == (p, q)
    print(f"Width {n}, depth {d}. Histories {a}. Extendible {b}. "
          f"Direct schedules {size:,}.")


def normalize(n, network):
    """Give the ports of the first matching successive labels.

    Assign the lesser of the two current labels to each minimum exit.
    This restores ascending comparisons on the new physical wires.
    """
    assert len(network[0]) * 2 == n
    labels = [None] * n
    for r, (i, j) in enumerate(network[0]):
        labels[i], labels[j] = 2 * r, 2 * r + 1
    result = []
    for row in network:
        edges = []
        for i, j in row:
            labels[i], labels[j] = sorted((labels[i], labels[j]))
            edges.append((labels[i], labels[j]))
        result.append(tuple(sorted(edges)))
    assert labels == list(range(n))
    return tuple(result)


def read_probes(net, bits, masks):
    q = normalize(18, net)
    full = (1 << (1 << 18)) - 1
    all_cuts = transcript(bits, q, full)
    active = visible(all_cuts)
    assert all(x & ~y == 0 for x, y in zip(all_cuts[-1], all_cuts[-1][1:]))
    requests = [digit_word(line) for line in
                (HERE / "balanced.txt").read_text(encoding="ascii").splitlines()]
    data = sum(1 << central_word(d) for d in requests)
    data |= 1 << label(18, 9)
    assert data & ~masks[9] == 0 and data.bit_count() == 1105
    # The first layer is given and acts trivially on the pair symbols.
    assert visible(transcript(bits, q[1:4], data)) == active[1:4]
    raw = bytearray(1 << 15)
    for a in product(range(3), repeat=9):
        if (0 in a and 2 in a) or a == (1,) * 9:
            x = central_word(a)
            raw[x // 8] |= 1 << (x % 8)
    five = int.from_bytes(raw, "little")
    assert visible(transcript(bits, q[1:5], five)) == active[1:5]


def wider(n):
    ref = read(n, ROOT / "networks" / f"{n}.txt")
    bits = columns(n)
    masks = levels(bits)
    full = (1 << (1 << n)) - 1
    assert sum(masks) == full
    assert [m.bit_count() for m in masks] == [comb(n, i) for i in range(n + 1)]
    data = transcript(bits, ref, full)
    assert all(x & ~y == 0 for x, y in zip(data[-1], data[-1][1:]))
    active = visible(data)
    for k in range(1, n):
        seen = visible(transcript(bits, ref, masks[k]))
        for t, row in enumerate(seen):
            assert set(row) <= set(active[t])
            if (1 << t) <= min(k, n - k):
                assert row == active[t]

    # solve() receives the boundary histories and the width only.
    k = n // 2
    keys = (0, k, n)
    cuts = transcript(bits, ref, sum(masks[j] for j in keys))
    layout = Layout(n, keys, cuts)
    assert layout.allowed(ref)
    stats = Counter()
    new = solve(layout, stats)
    assert new is not None
    if n == 18:
        read_probes(ref, bits, masks)
        assert list(map(len, layout.forced)) == [9, 8, 6, 8, 6, 6, 4, 6, 4, 2, 1]
    if n in (17, 18):
        assert new == read(n, HERE / f"rebuilt{n}.txt")
        assert sum(map(len, new)) == {17: 75, 18: 84}[n]
        # A second, scalar checker reads the exported physical matchings.
        import subprocess
        import sys
        for path in [ROOT / "networks" / f"{n}.txt", HERE / f"rebuilt{n}.txt"]:
            subprocess.run([sys.executable, "-B", str(ROOT / "check.py"),
                            str(n), str(len(ref)), str(path)], check=True)
    print(f"Width {n}. Rebuilt a depth-{len(ref)} sorter from "
          f"{sum(map(len, layout.forced))} visible gates on level {k}.")
