"""Extract saturated histories from an independently generated complete archive."""
from collections import Counter
from functools import cache
from pathlib import Path
import sys

@cache
def cost(code):
    v = int(code)
    return next(size for size in range(2,9) if v >> (3*size) == size)

histogram = Counter()
with Path(sys.argv[1]).open() as archive:
    for line in archive:
        score, *cycles = line.split()
        if sum(map(cost,cycles)) == 56:
            histogram[int(score)] += 1
print("histogram", *(f"{k}:{v}" for k,v in sorted(histogram.items())))
