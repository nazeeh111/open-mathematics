"""Check maximizing suffixes by direct assignment and subset enumeration."""
from pathlib import Path
import sys

rows = [list(map(int, line.split())) for line in Path(sys.argv[1]).read_text().splitlines()]
lines = Path(sys.argv[2]).read_text().splitlines()
scores = {}
checked = 0
for line in lines:
    if not line.startswith("witness "):
        continue
    _, prefix, cost, claimed, *word = line.split()
    raw = rows[int(prefix)-1]
    cycles = [tuple(map(int, entry)) for entry in word]
    assert raw[0] + sum(map(len, cycles)) == int(cost)
    partners = list(range(8))
    fresh = raw[15:23].copy()
    deps = []
    masks = []
    for cycle in cycles:
        old = partners.copy()
        support = sum(1 << m for m in cycle)
        deps.append(sum(1 << i for i,mask in enumerate(masks) if mask & support))
        masks.append(support)
        for m, other in zip(cycle, cycle[1:]+cycle[:1]):
            w = old[other]
            assert fresh[m] & (1 << w)
            fresh[m] ^= 1 << w
            partners[m] = w
    h = [0]*16
    for live, start in zip(raw[24::2], raw[25::2], strict=True):
        for chosen in range(1 << len(word)):
            units = start
            for i,cycle in enumerate(cycles):
                if chosen >> i & 1:
                    if deps[i] & ~chosen or masks[i] & ~live:
                        break
                    for m in cycle:
                        units |= 1 << (m//2)
            else:
                for t in range(16):
                    if not units & ~t:
                        h[t] += 1
    pair_sum = sum(h[t]-1 for t in (3,5,9,6,10,12))
    assert pair_sum == 4
    actual = h[15] + sum(h[15^(1<<i)] for i in range(4)) + pair_sum - 5
    assert actual == int(claimed)
    scores[int(cost)] = max(scores.get(int(cost),0),actual)
    checked += 1
for line in lines:
    if line.startswith("cost "):
        _, cost, _, cap = line.split()
        assert int(cap) == max(v for c,v in scores.items() if c <= int(cost))
assert checked and sum(l.startswith("prefix ") for l in lines)==3
print("Witness scores independently verified:", checked)
