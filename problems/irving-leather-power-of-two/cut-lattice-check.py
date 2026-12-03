"""Check the cut-lattice identities on all 880 recovered saturated swap words."""
from itertools import combinations
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
cuts = runpy.run_path(str(here / "aligned-tail-check.py"))["antichains"]
extrema = {}
by_rank = {}
incomparable = 0
for line in (here / "braid-splice-histories.txt").read_text().splitlines():
    moves = list(map(int, line.split()[2:]))
    heads = {head for _, head, _ in cuts(moves)}
    assert len(heads) <= 49
    for a, b in combinations(heads, 2):
        assert (a & b) in heads and (a | b) in heads
        if a & ~b and b & ~a:
            incomparable += 1
            assert 2 * (a & ~b).bit_count() in (4, 8)
            assert 2 * (b & ~a).bit_count() in (4, 8)
    counts = [1] * 256
    for move in moves:
        counts = [counts[s & ~move] + (counts[s] if move & ~s == 0 else 0)
                  for s in range(256)]
    heights = {}
    for head in sorted(heads):
        heights[head] = max([0] + [h+1 for earlier, h in heights.items() if earlier & ~head == 0])
    rank = max(heights.values(), default=-1)
    by_rank[rank] = max(by_rank.get(rank,0),counts[255])
    best, total = extrema.get(len(heads), (0, 0))
    extrema[len(heads)] = max(best, counts[255]), total + 1
print("full cuts, largest matching count, labeled words")
for size, (best, total) in sorted(extrema.items()):
    print(size, best, total)
print("incomparable pairs checked", incomparable)
print("largest observed count at each rank", sorted(by_rank.items()))
