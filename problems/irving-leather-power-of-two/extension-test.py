#!/usr/bin/env python3
"""Test the priced rows on actual histories and reconstruct strict lists."""
import runpy
import sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
assembly = runpy.run_path(str(here / "extension-assemble.py"))
ranks = runpy.run_path(str(here / "group-profiles.py"))
patterns = runpy.run_path(str(here / "window-test.py"))
bits = ranks["bits"]


def record(word):
    n = 16
    label = list(range(n))
    men = [[i] for i in label]
    women = [[i] for i in label]
    participants = []
    for cycle in word:
        before = [label[i] for i in cycle]
        assert len(set(cycle)) == len(cycle) >= 2
        after = before[1:]+before[:1]
        for i, j in zip(cycle, after):
            assert j not in men[i] and i not in women[j]
            men[i].append(j)
            women[j].insert(0, i)
            label[i] = j
        participants.append(list(zip(cycle, after)))
    pairs = sum(map(len, men))
    for row in men+women:
        row += [i for i in range(n) if i not in row]
    # Independent enumeration from the complete strict rankings.
    total, used, gen, _ = ranks["count"]((men, women), compare=True)
    assert len(used) == pairs and gen == len(word)
    print("  stable", total, "pairs", pairs, "generators", gen, flush=True)

    def past(side):
        last = [0]*n
        result = []
        for i, event in enumerate(participants):
            lower = 1 << i
            for edge in event:
                lower |= last[edge[side]]
            for edge in event:
                last[edge[side]] = lower
            result.append(lower)
        return result

    down = past(0)
    assert down == past(1)
    up = [sum(1 << j for j, mask in enumerate(down) if (mask >> i) & 1)
          for i in range(len(word))]
    all_events = (1 << len(word))-1
    links = [all_events ^ (u | v) for u, v in zip(up, down)]
    # Compare the antichain count from these links to the ranking count.
    def cliques(mask):
        result = 1
        while mask:
            t = mask & -mask
            mask ^= t
            result += cliques(mask & links[t.bit_length()-1])
        return result
    assert cliques(all_events) == total
    return participants, links


def data(events, links, shift):
    # There is at most one nonswap. Every position in its cycle is tested.
    lines = [[] for _ in range(32)]
    long = 0
    for i, move in enumerate(events):
        if len(move) > 2:
            assert len(move) == 3 and not long
            long = 1 << i
        for t in (shift, shift+1):
            a, b = move[t % len(move)]
            lines[a].append(i)
            lines[b+16].append(i)
    masks = [sum(1 << i for i in line) for line in lines]
    windows = [[] for _ in range(15)]
    counts = Counter()
    full = (1 << len(events))-1
    for line in lines:
        for i in range(len(line)):
            span = 0
            link = full
            for b, e in enumerate(line[i:]):
                span |= 1 << e
                link &= links[e]
                windows[b].append((span, link))
                z = link.bit_count()
                if b >= 6:
                    continue
                for j in (i-1, i+b+1):
                    if j < 0 or j >= len(line):
                        counts["ep", b, z] += 1
                    else:
                        child = link & links[line[j]]
                        counts["flow", b, z, child.bit_count()] += 1
                        counts["pen", b, z] += F(((link ^ child) & long).bit_count(), 3)

    for b, records in enumerate(windows):
        counts[b,] = len(records)
        for _, link in records:
            z = link.bit_count()
            if b <= 6:
                counts["u", b, z] += 1
                counts["a", b, z] += (long & link).bit_count()
                for mask in masks:
                    counts["h", b, z, (mask & link).bit_count()] += 1
                counts["h", b, z, 0] -= 2*(2+b)
            for r in range(13-b):
                if b > 6 and r < b:
                    continue
                for span, second in windows[r]:
                    if span & link != span:
                        continue
                    common = link & second
                    if b <= 6 and r < 11-b and r < z:
                        counts["w", b, z, r] += common.bit_count()
                    if r >= b:
                        counts[b, r] += 1
                        if b+2*r <= 10:
                            for mask in masks:
                                length = (mask & common).bit_count()
                                for j in range(r, length):
                                    counts[b, r, j] += length-j
    assert min(counts.values()) >= 0
    values = Counter({(): 1})
    for k, a in counts.items():
        sides = len(k) if type(k[0]) is int else 2 if k[0] in ("h", "w") else 1
        values[k] = F(a, 2**sides)
    return values


def check(name, word, model, expect):
    print(name, "events", len(word), flush=True)
    events, links = record(word)
    rotations = max(map(len, events))
    q = 1 if rotations == 2 else rotations
    average = Counter()
    for k in range(q):
        for index, a in data(events, links, k).items():
            average[index] += a/q if isinstance(a, F) else F(a, q)
    assert average[()] == 1 and average[0,] == 2*len(word)
    assert average[0, 0, 0] == 48*expect
    assert sum(x.bit_count() for x in links)*4 == average[0, 0]
    H = assembly["table"]()
    keys = assembly["price_list"]()
    cases = [True] if len(word) == 120 else [False]
    if len(word) == 119 and q == 1:
        cases.append(True)
    for swaps in cases:
        seven = assembly["previous"]["tables"]()["swaps" if swaps else "general"]
        for k in keys:
            row = assembly["coefficient"](k, model, H, seven, len(word), swaps)
            slack = sum(c*average[u] for u, c in row.items())
            assert (slack == 0 if k[0] == "eq" else slack >= 0), (k, slack)
        print("  choices", q, "swaps", int(swaps), "rows", len(keys),
              "v2", average[0, 0]/8, "v3", expect, flush=True)


def main(dest):
    sys.path.insert(0, str(dest / "code/sixteen/triples"))
    from model import model
    binary = patterns["exchanges"](patterns["square"](False))
    k = next(i for i in range(8, 16) if 14 in binary[i])
    j = next(i for i in binary[k] if i != 14)
    assert binary[7] == [14, 15]
    merged = binary[:7] + [[14, j, 15]] + binary[8:k] + binary[k+1:]
    check("binary", binary, model(120), 17592)
    rows = model(119)
    check("one deletion", binary[:-1], rows, 17273)
    check("one triple", merged, rows, 17239)
    del rows
    check("two deletions", binary[:-2], model(118),
          patterns["test"]("  link control", list(range(16)), binary[:-2])[1])


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        dest = Path(directory)
        assembly["gates"]["copy"](dest)
        main(dest)
