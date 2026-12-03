"""Replay the ordinary one-extra-form relaxation at the two remaining ranks."""
import json
from fractions import Fraction
from pathlib import Path
from ten_cover import equations

for rank in (11, 12):
    length = 2 * rank + 1
    path = Path(__file__).with_name(f"ordinary{rank}.json")
    counts = [Fraction(x) for x in json.loads(path.read_text())]
    rows, rhs, bounds, _ = equations(rank, 0)
    if len(counts) != len(bounds) or any(
        not low <= x <= high for x, (low, high) in zip(counts, bounds)
    ):
        raise ValueError("Shell bounds failed")
    for row, target in zip(rows, rhs):
        if sum(c*x for c, x in zip(row, counts)) != target:
            raise ValueError("Weight-enumerator equality failed")
    quotient, remainder = divmod(rank, 3)
    private = (4-remainder) * 4**(rank-quotient-1)
    if counts[length] or counts[length-1] < length*private:
        raise ValueError("Full-support or private-witness constraint failed")
    print(rank, "zero full support and private-witness lower bound", length*private)
