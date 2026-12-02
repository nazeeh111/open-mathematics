"""Replay the one-copy deletion obstruction and a global witness."""
from pilot import direct_accepts

edges = [(0, 1), (0, 2), (1, 3), (2, 4), (4, 5), (2, 6), (6, 7),
         (3, 8), (8, 9)]
colors = [6, 1, 2, 3, 1, 4, 1, 5, 2]
assert direct_accepts(edges, colors)
survivors = [(a, b) for a in range(1, 7) for b in range(1, 7)
             if direct_accepts(edges + [(0, 1)], [a] + colors[1:] + [b])]
assert survivors == []
# Align the two exterior stubs. The branches at vertex 3 follow
# the same relabeling (2->1, 5->3). Colors 5 and 6 remain available.
assert direct_accepts(edges + [(0, 1)], [6, 1, 1, 3, 1, 4, 1, 3, 1, 5])
print("Base accepted; 0/36 fixed-exterior completions; global witness accepted.")
