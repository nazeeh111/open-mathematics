"""Read the two pair obstructions directly from the saved rational table."""

from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parent
N = 15


def cut(data, side, selected):
    """Return the mean numbers of crossing and internal unordered pairs."""
    inside = crossing = total = Fraction(0)
    for z, s, t, r1, r2, r3, r4, amount in data["profiles"][side]:
        counts = z, s, t, r1, r2, r3, r4
        if sum(counts) != N or min(counts) < 0 or Fraction(amount) < 0:
            raise ValueError("Invalid pair profile")
        weight = Fraction(amount)
        first = N - z - s in selected
        second = N - z - t in selected
        total += weight
        if first != second:
            crossing += weight
        if first and second:
            inside += weight
    if total != comb(N, 2):
        raise ValueError("Pair masses must sum to 105")
    # Each column belongs to fourteen pairs. Four scalar multiples give
    # the single-column counts in the first row of the split table.
    mean = sum(Fraction(data[side][1][i]) / 4 for i in selected)
    if crossing + 2 * inside != (N - 1) * mean:
        raise ValueError("Single-column and pair counts disagree")
    return crossing, inside


def check_cuts():
    """Count the pairs explicitly in a cut of each possible size."""
    pairs = list(combinations(range(N), 2))
    for c in range(N + 1):
        crossing = sum(i < c <= j for i, j in pairs)
        inside = sum(j < c for _, j in pairs)
        for k in range(1, N):
            slack = 7 * k * (k + 1) + (14 - 2 * k) * inside - k * crossing
            if slack < 0 or slack != 7 * (c - k) * (c - k - 1):
                raise ArithmeticError((c, k))
    print("All 16 cut sizes and 14 choices of k passed.")


def main():
    check_cuts()
    data = json.loads((ROOT / "feasible_line15.json").read_text())
    source = (ROOT / "PairCuts.lean").read_text()
    constants = {name: int(value) for name, value in re.findall(
        r"^def (den|numW|numV) : Nat := (\d+)$", source, re.MULTILINE)}
    for side, group in (("W", {9}), ("V", {4, 10, 14})):
        crossing, inside = cut(data, side, group)
        # The chosen groups separate every unequal pair in the support.
        unequal = sum(Fraction(row[-1]) for row in data["profiles"][side]
                      if row[1] != row[2])
        if crossing != unequal:
            raise ValueError("An unequal pair does not cross the chosen cut")
        if side == "W" and inside != 0:
            raise ValueError("The certificate uses zero internal weight-nine pairs")
        cap = 14 + 12 * inside if side == "W" else 56
        if crossing <= cap:
            raise ValueError("The saved obstruction was not reproduced")
        if crossing != Fraction(constants["num" + side], constants["den"]):
            raise ValueError("The Lean input differs from the measured fraction")
        print(side, sorted(group), "crossing", crossing, "inside", inside)
        print("Excess over", cap, "is", crossing - cap)
    print("Both exact obstructions match the inputs in PairCuts.lean.")


if __name__ == "__main__":
    main()
