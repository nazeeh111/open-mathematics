"""Check all four replacement edges against the independently specified host."""
from itertools import product
from pilot import direct_accepts, named_constraints, accepts_constraints

# The right half is a disjoint copy with colors 1,3 and 2,4 interchanged.
half = [(0, 1, 1), (0, 2, 2), (1, 3, 3), (3, 4, 1),
        (1, 5, 4), (5, 6, 1), (2, 7, 5), (7, 8, 2)]
swap = [0, 3, 4, 1, 2, 5]
exterior = half + [(u+9, v+9, swap[c]) for u, v, c in half]
edges = [(u, v) for u, v, _ in exterior]
colors = [c for _, _, c in exterior]
assert direct_accepts(edges + [(0, 9)], colors + [0])
expanded = edges + [(0, 18), (18, 19), (18, 19), (19, 9)]
constraints = named_constraints(expanded)
for assignment in product(range(6), repeat=4):
    candidate = colors + list(assignment)
    assert not accepts_constraints(constraints, candidate)
    assert not direct_accepts(expanded, candidate)
print("Base witness accepted. All 1296 extensions of the fixed exterior rejected.")

# Relabel the right component to match the left endpoint palette.
recolored = [c for _, _, c in half] * 2 + [0, 3, 4, 0]
assert direct_accepts(expanded, recolored)
print("After permuting the right exterior, the whole expanded graph accepts six colors.")
