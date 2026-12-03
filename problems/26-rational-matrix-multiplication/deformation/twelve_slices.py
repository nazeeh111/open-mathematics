"""Exhibit forty retained products computing twelve independent output slices."""
from mixed_pool import ROOT, SEEDS, load
from core_construct import exact_rank

# One-based indices in the archived JSON fixtures.
OMITTED = ([9,12,19,22,25,28,32,35], [10,12,33,34,40,42,47,48])

for name,slots in zip(SEEDS, OMITTED):
    terms=load(ROOT/name)
    selected=[terms[i-1][0] for i in slots]
    ranks=[exact_rank([f[axis] for f in selected]) for axis in range(3)]
    right_output=exact_rank([[v*w for v in f[1] for w in f[2]] for f in selected])
    assert ranks==[8,8,4] and right_output==8
    print(name, 'omitted slots', slots, 'factor ranks',ranks,
          'right/output paired rank',right_output)
